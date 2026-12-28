From Candidate Require Import ProofBatch0059 ProofBatch0050 ProofBatch0049 ProofBatch0013 ProofBatch0004 ProofBatch0047 ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0035 ProofBatch0001 ProofBatch0042 ProofBatch0005 ProofBatch0029 ProofBatch0044 ProofBatch0041 ProofBatch0008 ProofBatch0027 ProofBatch0009 ProofBatch0056 ProofBatch0045 ProofBatch0026 ProofBatch0037 ProofBatch0012 ProofBatch0028 ProofBatch0006 ProofBatch0038 ProofBatch0007 ProofBatch0033 ProofBatch0030 ProofBatch0034 ProofBatch0031 ProofBatch0043 ProofBatch0018 ProofBatch0003 ProofBatch0015 ProofBatch0019 ProofBatch0023 ProofBatch0046 ProofBatch0048 ProofBatch0022 ProofBatch0053 ProofBatch0052 ProofBatch0016 ProofBatch0010 ProofBatch0017 ProofBatch0011 ProofBatch0025 ProofBatch0032 ProofBatch0039 ProofBatch0040 ProofBatch0036 ProofBatch0051 ProofBatch0055 ProofBatch0054.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE Observations SubmissionModel.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.

Module QaMv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaWj QcwB QcwD QaOU Qbzc QfC Qfu Qad Qae QcL QG Qa7 QJ Qan Qaf QT QN QU Qav Qak Qai Qac Qbzi QdS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
has_word(set_locals ls(dec_clock s))(strlit "m")h ->has_word s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(entry_locals s _ _ _ _ _ _ _ _ [v;out] C (proj2(proj2 wrapper_decls)) Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold has_word in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import QJN Qa6O QIG Qb2H QbpH Qbsr Qa2L Qdb QeP Qdg QQ.
Definition execution_index_entries {F}(start:state 64 F):=forall en site caller args ls,
reached QG.entry_call start(function_body guestFn_execute_block)en ->lreach(function_body guestFn_execute_block)en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
In args execute_builder_args ->execution_index_inputs start(set_locals ls(dec_clock caller)).
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached QG.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
exists mark,has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_builder_owner start entry (proj1 M) At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:builder_argument_bounds start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(initialized_header_transaction_inputs input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(initialized_header_withdrawal_inputs input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(builder_input_from_arguments start c xs ls (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Lex) Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table (N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite <-Eq in F.
destruct F as(mark & arr & n & Fields & Order & Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached QG.entry_call start(function_body guestFn__node_rlp_fill)fill ->
exists h node,has_word fill(strlit "node")node /\node<>n2w 0 /\
(typed_encoding_root fill h node \/exists en site caller args,
reached QG.entry_call start(function_body guestFn_compute_state_root)en /\
lreach(function_body guestFn_compute_state_root)en site caller /\calls_here site(strlit "mpt_root")args /\
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) /\
state_frame caller=state_frame fill /\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root & h & node & Root & H & Dom & LoadNode & N & Nd & Frame & Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(reached_root_owner start root C Root)as(body & en & site & caller & args & ls & At & Path & Call & Enter & -> & Cases).
destruct Cases as[(-> & ->)|(-> & Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark & Mark & Handle).
pose proof(lreach_code _ _ _ _ (path_code _ _ C _ _ At) Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold has_word in Bound;rewrite Mark in Bound;injection Bound as <-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _ (conj (eq_sym Frame) LoadNode))))).
pose proof(lreach_code _ _ _ _ (path_code _ _ C _ _ At) Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QaMv.

Module Qbng.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qba2 Qa2L Qbih Qa0d QG QJ Qan Qa7 QT QN QU Qac QQ Qav Qak QeP Qdg Qai.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaWj QaDJ Qbgh Qvh Qbii.
Import Q5e QaMv Qa6O.
Theorem measured_walk_from_mixed_roots input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
separated_index_rows start ->execution_index_entries start ->
state_root_disjoint_pools start ->measured_finish_sites QG.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Pairs))as[Prior Saved].
apply(measured_from_dv_roots start (proj1 M)).
{ intros fill At;destruct(reached_fill_setup start fill M Base Prior Saved At)as(Map & Arenas & _ & Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(mixed_fill_layout_cases input ctxt s0 k fill D Pairs Row Entries At)
as(h & node & Node & Non & [Typed|(en & site & caller & args & En & Path & Call & Args & Eq & Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(reached_fill_cache_misses start fill (proj1 M) At)as(root & handle & n & _ & _ & _ & _ & _ & N & _ & _ & Tag & _ & Miss & _ & Digest).
unfold has_word in N;rewrite Node in N;injection N as <-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)
ltac:(now rewrite Same) ltac:(now rewrite Same))as(hp & live & kinds & Pool & In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(dv_pool_state_frame caller fill hp live kinds Eq Pool)In))).
Qed.

Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q0h QT Qn5 Qav Qak QoN Qdg QQ Qoc QJ Qly QCk QBX QN Qvk QV6 QG Qpc QZ5 QAO.

Open Scope N_scope.

Import Qbij.
Import Qa2L.
End Qbng.

Module QddL.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaKv Qbkm QaXo QaOU QTZ QFR QKr QU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem tracked_publish_full_index_handle `{pair_check : DescriptorPairCheck} {F}
(s t:state 64 F) h root ret arr n:
has_word s(strlit "m")h ->has_word s(strlit "root")root ->typed_returned_node s h root ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
typed_root_handle t h /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(pool_returned_root s h root)).
destruct Node as(hp & live & kinds & Pool & _ & In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End QddL.

Module QcwF.
Import QaKv.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QbVV Qfs Qbgb QcL Qab Qak QG QaP Qav Qx0 Qaoi.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qby8 QcA Qau Qaz9 Qao.
Import Qa86 QbvD QbGJ QHM QTZ Q8g QaZ QbQ.
Local Opaque guestAst guest_table evaluate.
Import Qb9O Qbh5 Qai QbvE.

Import QbCR Qbeq QcjL QaXo QeF QaOU Qd6 Qb9M Qagx QbcK Qbgb.
Import Qa6O QbCS.
Local Opaque guestAst.
Definition separated_setter_effect `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached QG.entry_call start setter_body s ->has_word s(strlit "m")h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->(indexed_value_range h ptr len /\len<>n2w 0) ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
typed_root_handle t h /\tracked_indexed_descriptor_values t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@separated_setter_effect positive_descriptor_check _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values (key & Key & Safe) Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
exact(Effect (set_locals ls(dec_clock st)) mid h arr n ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good Vst Room Ord Call).
Qed.
End QcwF.

Module QcOs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import QN QaA QU Qmw QaKv Qap QajF Q0Z QXL QeF QaXo Qbq QaL QQ QbCS QddL Qbkm Qaf QmW QJ QaU QcwF Qtq QcvS QbP7 Qwg QtX QG QcNv QaOU QcvZ Qe2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall (s t:state 64 F) h node vp vl arr count,
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Theorem separated_typed_setter_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_update_arm s ->
has_word s(strlit "m")h ->has_word s(strlit "root")old ->memory s h=Word old ->encoded_index_paths s h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->indexed_value_range h ptr len ->len<>n2w 0 ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec (w2n len) 0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite <-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_ & Lo & _);change(w2n sponge_frontier<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0))) end.
{ cbn [eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn [ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(take_false _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp & r & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) & (_ & _ & Edges) & Stored & Member).
rewrite Cell in Stored;injection Stored as <-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[trie_block_tag]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len (Valid & Nz) V Size (out & dst & O & D & OL & DL) E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(returning_binding_route _ _ _ _ _ _ _ _ E)as(en & last & Edge & Tail & ->).
pose proof(indexed_path_key_binding start s en h M B At H Own Edge)as(Hm & Data).
pose proof(setter_hash_above_sponge start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:key_workspace_end out<=w2n arr)by(unfold key_workspace_end;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields & Ven).
assert(Args:has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _(proj1 M)_ _ At) Edge) as(pc & ls & rt & val & z & _ & _ & ->).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge) as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & end_ & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail) as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read) as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(returning_sequence p q st end_ ret eq_refl Rest) as(before & Step & Store) end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _)) as Site.
assert(Data':encoded_index_paths(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & o0 & d0 & root & sec & live & kinds & key & sz & Graph & Pair & More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:has_word (set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:has_word (set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE & LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in *.
assert(Args':has_word row(strlit "vptr")ptr /\has_word row(strlit "vlen")len)by(unfold row,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h (encoded_index_paths_valid row h Data') Fields) (proj1 Args') (proj2 Args') Valid Nz Ven Size Internal Step)as(r & Hafter & Rafter & Node & Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End QcOs.

Module Qbgi.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcOs QcwF Qa6O QcNE QcND QaKv QQ QG QN QU Qak Qav Qan QaLT.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem execution_internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
internal_index_insertion start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(framed_tracked_typed_internal_insert_update false start s t h node vp vl arr count (n2w 0)
M B At H Old Own Cell Nz Tags Typed P L Range Values Room (N.le_0_l _) I
(framed_tracked_typed_extension_rows_closed false start h (n2w 0) arr count M B) Run).
Qed.

Theorem initialized_execution_index_rows input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
separated_index_rows(set_clock k s0).
Proof.
intros D;apply(separated_rows_via_setter input ctxt s0 k D).
apply separated_descriptor_setter.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- exact(declaration_base _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qbgi.

Module QaWl.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qah QJ QN Qbb QeL QkJ QaHl.
Definition published_withdrawals_key:=strlit "wd_rlp_slices".
Local Definition after_publication f:=after_init_name f && negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:
forallb(entry_ok published_withdrawals_key after_publication)(functions guestAst)=true /\
keeps_key published_withdrawals_key after_publication withdrawal_builder_tail=true /\
keeps_key published_withdrawals_key after_publication (binding_continuation header_binding)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem execution_withdrawal_pointer {F}(header last resumed caller:state 64 F) r site:
code header=guest_table -> code resumed=guest_table ->
evaluate(withdrawal_builder_tail,header)=(r,last) ->
FLOOKUP(globals resumed)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key ->
reached(binding_continuation header_binding)resumed site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals header)published_withdrawals_key.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed & Tail & Cont).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(run_keeps_key _ _ Closed (_,header) C Tail _ _ Run).
Qed.
End QaWl.

Module QaGS.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbr QaPJ QaV QeL QN QG QaA Qax QaWl QaHT Qab Qao QdX Qdb Qaf Qfg Qbc.
Local Definition at_execute(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:
guest_sites header_bind_mark QG.entry_call=[header_binding] /\
forallb(cut_entry header_bind_mark at_execute (fun _=>true))(functions guestAst)=true /\
before_cut header_bind_mark at_execute (fun _=>true) QG.entry_call=true /\
before_cut header_bind_mark at_execute (fun _=>true) exec_call=false /\
forallb(excluded_entry at_execute outside_system)(functions guestAst)=true /\
excludes_site at_execute outside_system payload_header_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.





Import Qeo QeZ QaHl QfJ Qag.
Local Definition at_withdrawal_builder(p:prog 64):=match p with
|Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition header_children f:=header_trie_leaf f && negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:
forallb(excluded_entry at_withdrawal_builder header_children)(functions guestAst)=true /\
checked_spine at_withdrawal_builder header_children payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem execution_uses_published_pointer {F}(en rows caller h fin:state 64 F) ret site:
code en=guest_table ->reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path at_withdrawal_builder header_children Closed payload_header_body Spine en rows withdrawal_builder_tail C At eq_refl)as P.
destruct(evaluate(withdrawal_builder_tail,rows))as[result last]eqn:E.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(t & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
unfold memory_globals in Same;injection Same as Mem G.
eapply (execution_withdrawal_pointer rows last (set_var(strlit "hdr")ret(set_locals(locals h)fin)) caller _ site);[exact(path_code _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|exact E| |exact Path].
change(FLOOKUP(globals fin)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key);rewrite G;reflexivity.
Qed.
Import QsQ QcM Qau.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q
|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None
|_=>None end.
Lemma returned_tail_sound {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & _).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qau.seq_return_after p1 p2 st fin ret (fun x y v E=>byte_flow_sound p1 Fall x y _ E) Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & _).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:
returned_tail at_withdrawal_builder payload_header_body=Some withdrawal_builder_tail.
Proof. vm_compute;reflexivity. Qed.



Import Qb3 Qah QQ.
End QaGS.

Module Qcks.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaWl QaGS QaHl Qbsr Qb2H QIG Qb3 QQ Qak Qav Qaf QJ QG Qa7 QaL QeZ Qdg Qau QaA QcA QfM Qao Qdb Qaa QT QN Qap Qad Qae Qd6 Qfu QcL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma caller_spine_lexical {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qcks.

Module QbQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QdH.

Import Qfh QlB.
Import QfG Qbkh QaL Qfs Qfp Qdb Qab.
Import QeZ Qf1 QfJ.
Import Qf4 QbLp QaGS Qch Qdz Qcd QeU QaHl Qbsr Qak QU.
Local Definition at_withdrawal_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:
prefix_target at_withdrawal_count [strlit "wr"] withdrawal_root_body=Some after_header_trie /\
output_tail_floor_check withdrawal_root_body=true /\
forallb(excluded_entry at_withdrawal_count Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem header_withdrawal_array_apart {F}(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(strlit "wr")dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ withdrawal_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "wr") withdrawal_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct withdrawal_count_path as(WP & Flow & Obs).
destruct(checked_prefix _ _ _ _ WP withdrawal_root_body bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(strlit "wr")dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_withdrawal_count withdrawal_root_body bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct(header_withdrawal_builder_state post last next dst ret (path_mapped _ _ _ _ Mb Path) HpPost W E)
as(arr & top & count & u & end_ & Pub & Phase & Count & Arr & Nwd & Wr & _ & Fits & CapTop & _).
assert(U:u=rows).
{ destruct QaGS.withdrawals_spine as(Cl & Sp).
apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in *;lia]].
Qed.
End QbQE.

Module QcOt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QU Qdg QY.
Import Ast.
Import SourceSemantics.
Import Qcj8 QfC QT QJ QG Qai Qfu Qad QcL QaP Qap Qd6 Qe0 Qa31 QZ Qci.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem builder_preserves_input_descriptors input ctxt s0 k s t hdr dst lower ret mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
indexed_descriptor_call s mark arr n ->(0<n ->descriptor_order start hdr arr) ->
(0<n ->w2n sponge_frontier<=w2n arr) ->allocated_through(w2n hdr)(globals s) ->
sponge_block_table s hdr ->has_word s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->indexed_descriptor_values t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_ & _ & _ & _ & Room & Values).
destruct(Values j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j).
{ unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:descriptor_order start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia) ltac:(lia)
(conj P (eq_ind_r (fun a=>memory s a=Word len) L Len)) Alloc Tab Out ltac:(lia) Fit Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End QcOt.

Module Qcam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaWl QaGS QaHl Qbsr Qb2H QIG Qb3 QQ Qak Qav Qaf QJ QG Qa7 QaL QeZ Qdg Qau QaA QcA QfM Qao Qdb Qaa QT QN Qap Qad Qae Qd6 Qfu QcL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qcks QbQE QcOt QaWk QbpH QeP Qeo QfC QdS Qab Qdy QY Qak Qav QU.
Theorem returning_header_withdrawal_values input ctxt s0 k en rows ret last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->evaluate(withdrawal_builder_tail,rows)=(Some(panSem.Return ret),last) ->
exists after hdr mark arr n,reached QG.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) /\
reached QG.entry_call start after_withdrawal_trie after /\heap_ptr_at rows mark /\ has_word rows(strlit "nwd")(n2w n) /\ w2n sponge_frontier<=w2n arr /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values after arr mark n /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\w2n mark<=w2n heap_limit.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ En)as Ce.
destruct QaGS.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.

destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Run)as(fin & Whole & Same).
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(header_withdrawal_array_apart en fin rows base ret (path_mapped _ _ _ _ M En) BaseEn Cap0 Whole Hit)
as(dst & array & Dest & Array & Dlow & Apart & End).
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in Run.
destruct(returning_sequence call _ rows last ret eq_refl Run)as(mid & Called & _).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_inputs input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as(hdr & mark & arr & n & out & A & Hp & Bound & Room & Values & Order & Low & Cap & Table).

assert(ArgVals:arr=array /\out=ValWord dst /\ has_word rows(strlit "nwd")(n2w n)).
{ unfold withdrawal_args in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold has_word;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [-> Nwd]].
pose proof(reached_trans _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached QG.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached QG.entry_call start(function_body guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=function_body guestFn_build_mpt_indexed /\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_ && _)%bool;split;congruence. }
destruct B as[-> ->].
destruct(entry_locals rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_ & EqLs);subst ls.
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
assert(Front:w2n sponge_frontier<=w2n array)by(destruct Tab0 as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold indexed_descriptor_values;cbn[set_locals memory].
eapply(builder_preserves_input_descriptors input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt heap_limit);lia.
- exact Body.
- lia.
Qed.
End Qcam.

Module QddM.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qagc QaeS Qahz Qts QtH Qap QY Qci Qgr Qa1 QaZ Qae.
Import Qajc Q5r QcM QaM.
Import list.
Import QcvP Qad QaU.
Import Qagc QaeS Qahz Qts QtH Qap QY Qci Qgr Qa1 QaZ Qae.
Import Qajc Q5r QcM QaM.
Import QcL QbT QaL ProtectedGlobal QaW QJD Qau.
Import Qcj1 Qb2k Qaee QaG QdG QeJ.
Theorem header_request_hash_memory {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n base ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\forall a,above_sha_before hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_outside entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Fit Prefix Run)as(G & W).
exact(conj G W).
Qed.
Theorem header_final_keccak_memory {F}(s t:state 64 F) dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\forall a,w2n sponge_frontier<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Fit E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(word_keccak_call_frame s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n (proj1 M) St Pad Dst Len As Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia) Fit Hash (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn[word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QddM.

Module QddN.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QFf Qagx Qaqc Qaoi.
Import QcL Qau3 Qyf Qap Qb9 QaD Qaj QQ Qbp Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdG Qazs Qwg Qax3 QcS Qes QayW QJD QdT QbW QaA QaU Qhl.
Local Opaque guestAst guest_table evaluate.
Import QaMs QaNi QFR QsQ QuU Qtq.
Import QbP Qat QaRs QfB QaLS QaI.
Import QaQB QaVm.
Import Qko Qci Qai7 QVh QcA Qau Qj6.
Import QaUy QaVn.
Import QaWf Qac4 QPN QaYQ QaXk QaXl Qa2I.
Import Qai Qzg Qao Qa1s QaXn QaPI QHM Qagx QafH Qad Qmh Qc2.
Import Qbgc QfG Qbh7 QfJ Qfs QfH Qfh QeL Qdb QdX.
Import QbvG.
Import QfM QbP4 QaY.
Import QbV2 Qagc.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QddM Qb2k Qcj1 QbQl QbV7 Qahz Qts QtH QbT Qd6 Qe0 QfC QZ Qau QaM.
Theorem withdrawal_header_suffix {F}(start s t:state 64 F) mark arr nwd rh bh ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_withdrawal_trie s ->
allocated_through(w2n mark)(globals s) ->w2n sponge_frontier<=w2n arr ->w2n arr+16*nwd<=w2n mark ->
has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->
indexed_descriptor_values s arr mark nwd ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
indexed_descriptor_values t arr mark nwd.
Proof.
intros M0 Base At (base & Hp & Low & Limit) Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.

pose proof(reached_trans _ _ _ _ _ _ At Site)as Pub.
pose proof(request_hash_sha_globals start u M0 Base Pub)as SG.
pose proof(request_hash_keccak_layout start u M0 Base Pub)as Layout.
assert(R:has_word u(strlit "rh")rh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:has_word u(strlit "bh")bh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak u fin ret eq_refl Tail)as(y & SHA & Kec).
destruct(header_request_hash_memory u y base top n rh mark (path_mapped _ _ _ _ M0 Pub) SG Hz (proj2 Range)
eq_refl R Bound Low (proj1 Range) ltac:(pose proof(w2n_lt arr);lia) Pref ltac:(lia) SHA)as(G & Wsha).
assert(By:has_word y(strlit "bh")bh)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ SHA);exact B).
assert(Ly:keccak_scratch_layout y sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_memory y fin bh ret (mapped_preserved _ _ _ _ SHA (path_mapped _ _ _ _ M0 Pub))
Ly By ltac:(pose proof(w2n_lt arr);lia) Kec)as(_ & Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by (try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(indexed_descriptor_values fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr & len & P & L & Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia.
Qed.
End QddN.

Module QcwG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QdH.

Import Qfh QlB.
Import QfG Qbkh QaL Qfs Qfp Qdb Qab.
Import QeZ Qf1 QfJ.
Import Qf4 QbLp QaGS Qch Qdz Qcd QeU QaHl Qbsr Qak QU.
Import QbQE QbQm Qcj Qdy Qcks Qa7.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:
prefix_target at_count [digest_key which] (digest_body which)=Some after_header_trie /\
output_tail_floor_check (digest_body which)=true /\
forallb(excluded_entry at_count Qcd.writer_family)(functions guestAst)=true /\
returned_tail QaGS.at_withdrawal_builder after_header_trie=Some withdrawal_builder_tail /\
checked_spine QaGS.at_withdrawal_builder QaGS.header_children after_header_trie=true /\
keeps_local (digest_key which) after_header_trie && nobind (digest_key which) after_header_trie=true /\
keeps_local (strlit "wr") after_header_trie && nobind (strlit "wr") after_header_trie=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.

Theorem late_digest_before_withdrawals {F} which(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(digest_key which)dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which) as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ (digest_binding which) Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct(digest_count_path which)as(WP & Flow & Obs & RP & Sp0 & Keep & KeepWr).
destruct(checked_prefix _ _ _ _ WP (digest_body which) bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(digest_key which)dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_count (digest_body which) bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct QaGS.withdrawals_spine as(Cl & Sp).
assert(Unique:forall u,reached after_header_trie post withdrawal_builder_tail u ->u=rows).
{ intros u Pub;apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(returned_tail_sound _ _ _ RP _ post post last ret (reached_root _ _) E)as(again & fin2 & Pub & _).
pose proof(spine_caller_path _ _ Cl after_header_trie Sp0 post again withdrawal_builder_tail (proj1(path_mapped _ _ _ _ Mb Path)) Pub eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(lreach_lkeep _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(header_withdrawal_array_apart s t rows hdr ret M H Cap Run Hit)as(wd & arr & Wr & Arr & Dlow & Apart & End).
assert(Wpost:has_word post(strlit "wr")wd)by(unfold has_word in *;rewrite <-WrEq;exact Wr).
destruct(header_withdrawal_builder_state post last next wd ret (path_mapped _ _ _ _ Mb Path) HpPost Wpost E)
as(arr2 & top & count & u & end_ & Pub2 & _ & _ & Arr2 & _ & _ & _ & Fits & _).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as <-.
exists dst,arr;split;[unfold has_word;rewrite KeyEq;exact W|split;[exact Arr|unfold next in *;lia]].
Qed.
End QcwG.

Module Qckt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaWl QaGS QaHl Qbsr Qb2H QIG Qb3 QQ Qak Qav Qaf QJ QG Qa7 QaL QeZ Qdg Qau QaA QcA QfM Qao Qdb Qaa QT QN Qap Qad Qae Qd6 Qfu QcL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qcks Qeo Qab Qdy QdS QY QU QaP QjX.
Definition published_count_at_return {F}(start en fin:state 64 F)(n:N):=
exists si pl (hdr:word 64),has_word en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\w2n(pl+n2w 56)%w+8<=w2n hdr /\digit_workspace_before start(pl+n2w 56)%w /\
allocated_through(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) ->
has_word rows(strlit "nwd")(n2w n) ->published_count_at_return start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ En)as Ce.
destruct QaGS.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_count input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as[(si & pl & count & hdr & Si & Obj & Original & Nwd & _ & Front & Room & Digit & Kept) _].
unfold has_word in Num,Nwd;rewrite Num in Nwd;injection Nwd as <-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qckt.

Module Qcku.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaWl QaGS QaHl Qbsr Qb2H QIG Qb3 QQ Qak Qav Qaf QJ QG Qa7 QaL QeZ Qdg Qau QaA QcA QfM Qao Qdb Qaa QT QN Qap Qad Qae Qd6 Qfu QcL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qcks QbQE QcOt QbpH QeP Qeo QfC QdS Qab Qdy QY Qak Qav QU.
Import Qcam QddN QcwG QbQm Qch Qcd Qck QaP Qa1 Qcf QbR Qej Qbb Qah Qdz Qag Qax QaWk QaM.
Local Definition at_requests(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:
forallb(excluded_entry at_requests Qcd.writer_family)(functions guestAst)=true /\
output_tail_floor_check withdrawal_builder_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qckt.
Theorem returned_header_count_and_descriptors input ctxt s0 k en fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start payload_header_body en ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists rows arr n hdr mark,reached payload_header_body en withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals fin) /\(indexed_descriptor_values fin arr mark n /\ published_count_at_return start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(returned_tail_sound _ _ _ QaGS.withdrawals_on_return _ en en fin ret (reached_root _ _) Run)
as(rows & last & Hit & E).
destruct(returning_header_withdrawal_values input ctxt s0 k en rows ret last D Sites En Hit E)
as(after & hdr & mark & arr & n & Rows & Addr & Called & After & Hp & Num & Front & Bound & Room & Values & Order & Table & Cap).
destruct QaGS.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail (proj1 Me) Hit eq_refl)as P.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(z & Whole & Same);rewrite Run in Whole;injection Whole as <-.
unfold memory_globals in Same;injection Same as Mem G.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(late_digest_before_withdrawals true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh & arr1 & R & A1 & RhBase & Rlow & _).
destruct(late_digest_before_withdrawals false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh & arr2 & B & A2 & _ & Blow & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as <-;injection A2 as <-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args)in *.
assert(FinHeap:allocated_through(w2n mark)(globals fin)).
{ rewrite G;eapply(returning_marked_heap_floor withdrawal_builder_tail rows last (w2n mark) ret (path_code _ _ (proj1 Me) _ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached withdrawal_builder_tail rows after_withdrawal_trie after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs & Flow).
pose proof(observed_output_floor at_requests withdrawal_builder_tail rows after after_withdrawal_trie (w2n mark) Obs
(path_code _ _ (proj1 Me) _ _ Hit) Flow (ex_intro _ mark (conj Hp(conj(N.le_refl _)Cap))) Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(discard_call_locals _ _ _ _ Called).
assert(Rh:has_word after(strlit "rh")rh)by(unfold has_word;rewrite Local;exact R).
assert(Bh:has_word after(strlit "bh")bh)by(unfold has_word;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs & tab & B0 & _ & _ & Gap & Fit & _).
exists bs;split;[|lia].
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold indexed_descriptor_values;rewrite Mem;exact(withdrawal_header_suffix start after last mark arr n rh bh ret M
(declaration_base _ _ _ D) After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qcku.

Module Qbik.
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
Import Qav QY QU Qat Qaj QZ QdU Qap Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdX Qfr Qa0 Q00.
Local Definition exec_marker(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(excluded_entry exec_marker outside_system)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition execution_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s exec_call sys ->
exists t,follows_route ds from s target t /\reached target t exec_call sys.
Lemma execution_route_seq ds a b target:exec_marker(Seq a b)=false ->excludes_site exec_marker outside_system a=true ->
execution_route_through ds b target ->execution_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:exec_marker exec_call=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_bound ds key sh f args q target:outside_system f=true ->
execution_route_through ds q target ->execution_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ outside_constructor _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_stop p:execution_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem execution_crosses_versioned:execution_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
Theorem execution_crosses_validation:execution_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
End Qbik.

Module QddO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qa0 Qbm QdV QaO QbA Qws QdQ QkJ.
Open Scope N_scope.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae.
Import QbG Qdb Qci.
Import QaA QfL QaHT QaAb Qb6 QdC Qbu.
Import QfK QaOW QaHm Qara.
Import QaZ Qcp QaL Qeo Qag Qce Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q00 QaN8 QbT QaNk QgQ QbP Qab QbW.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal Qap Qfr QaEg QfR QcL Qai Qs8 QaO Qb2v.
Import Qbik QaA.
Theorem execution_versioned_memory {F}(start s sys:state 64 F)(hdr:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start block_hash_allocation s ->
reached block_hash_allocation s exec_call sys ->
allocated_through(w2n hdr)(globals s) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
exists t,reached QG.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t exec_call sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(execution_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(QaW.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(QaW.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ exact(conj Si Keep).
Qed.
End QddO.

Module QbWf.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qa0 Qbm QdV QaO QbA Qws QdQ QkJ.
Open Scope N_scope.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae.
Import QbG Qdb Qci.
Import QaA QfL QaHT QaAb Qb6 QdC Qbu.
Import QfK QaOW QaHm Qara.
Import QaZ Qcp QaL Qeo Qag Qce Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q00 QaN8 QbT QaNk QgQ QbP Qab QbW.
Import extra.
Import Qah Qbb QkX Qaa ProtectedGlobal QfR QcL.
Import Qbik Qfr Qbc QddO QaA Qfg.
Theorem execution_validation_memory {F}(start b sys:state 64 F)(hdr:word 64):
mapped start ->reached QG.entry_call start vvh_site b ->reached vvh_site b exec_call sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->
exists s,reached QG.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s exec_call sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(execution_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import QeP Qdg Qav QbpH.

Import Qai.
Theorem execution_constructor_to_validation_cut {F}(start resumed before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock before ->
reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached QG.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip block_hash_allocation)resumed exec_call before)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
assert(S:reached QG.entry_call start block_hash_allocation resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(execution_versioned_memory start resumed before floor lower M Base S Tail Heap Pr Sv Cut)
as(b & V & ToB & Next & A & H & _ & W).
destruct(execution_validation_memory start b before floor M V Next A H)
as(v & Valid & ToV & Path' & Av & Hv & _ & W').
assert(From:reached constructor_tail resumed block_hash_allocation resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(reached_trans _ _ _ _ _ _ From (reached_trans _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.

Theorem execution_constructor_to_validation {F}(start resumed before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached QG.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_constructor_to_validation_cut start resumed before floor 0 M Base Prior Saved (N.le_0_l _) At Path Heap).
Qed.
End QbWf.

Module Qcan.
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
Import QcL QeL QaV Qbr QdW Qbm Qez Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QdX QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qay Qgs Qgp Qgq Qfr.
Import Qgt Qgj Qc0 Qf0 Qau.
Import Qbik QbWf QaA Qfg QbvO Qej QcW.
Theorem execution_validated_memory_above_workspace input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start validation_site v ->reached validation_site v exec_call before ->
guest_arenas v ->allocated_through(w2n(floor:word 64))(globals v) ->
(exists ws,FLOOKUP(globals v)workspace_key=Some(ValWord ws) /\w2n ws+640<=low) ->
exists env,reached QG.entry_call start environment_setup env /\reached environment_setup env exec_call before /\
allocated_through(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next (hp & fp & sp & P & O) (top & Hp & Low & High) (ws & W & Region).
rewrite(proj1 P)in Hp;injection Hp as <-.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start v M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)v exec_call before)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Qbik.outside_constructor validation_call _ _ before (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,v)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in *.
assert(At:reached QG.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
destruct(returning_validation_words en mid floor ws hp fp sp rv Ms P O Low Sc (validator_division_frame start en ws M At W) Body)as(H & Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.

Theorem execution_validated_memory input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start validation_site v ->reached validation_site v exec_call before ->
guest_arenas v ->allocated_through(w2n(floor:word 64))(globals v) ->
(exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->
exists env,reached QG.entry_call start environment_setup env /\reached environment_setup env exec_call before /\
allocated_through(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor (bs & B & Low).
destruct(initialized_validator_after_digits input ctxt s0 k v D Visit)as(bb & ws & Bs & W & Room).
rewrite B in Bs;injection Bs as <-.
eapply(execution_validated_memory_above_workspace input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qcan.

Module Qb2I.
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
Import Qgs Qgp Qgq Qfr.
Import Qgt Qgj Qc0 Qf0 Qau.
Import Qgv Qgl QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import QdT Qk5 Qho.
Import Qbik Qbb QdX QfK QaA QfR QbWf QeP Qdg QcW.
Local Example outside_execute_call:forallb(excluded_entry Qbik.exec_marker after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma execute_suffix_caller {F}(s t:state 64 F):
code s=guest_table ->reached execute_suffix s exec_call t ->s=t.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(_ & Eq)|(child & child_state & E & Rest)];[congruence|].
inversion E;subst.
match goal with A:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(excluded_reach _ _ outside_execute_call _ _ _ _ (child_code _ _ _ _ C E) No Rest)as Bad;discriminate Bad.
- pose proof(excluded_reach _ _ outside_execute_call exec_tail u exec_call t (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma execution_environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

Import Qai.
Theorem execution_environment_preserves_cut {F}(start s before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock before ->
reached QG.entry_call start environment_setup s ->reached environment_setup s exec_call before ->
allocated_through(w2n floor)(globals s) ->
allocated_through(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next (ptr & Ptr & Low & High).
pose proof(path_clock_bound _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(execution_environment_route _ s before (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Ms) _ _ At) Rest)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
split.
- rewrite <-(f_equal snd Mg:globals last=globals before);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
- intros a Bound;rewrite <-(f_equal fst Mg:memory last=memory before);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.

Theorem execution_environment_preserves {F}(start s before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start environment_setup s ->reached environment_setup s exec_call before ->
allocated_through(w2n floor)(globals s) ->
allocated_through(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_environment_preserves_cut start s before floor 0 M Base Prior Saved (N.le_0_l _) Site Next H).
Qed.
End Qb2I.

Module Qb2J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaA QbWf Qcan Qb2I QQ QG QJ Qdg QeL Qfg Qap QaP Qak Qav Qaa QjX QbvQ QhR QN QT Qej.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_payload_word_to_caller input ctxt s0 k resumed before (floor slot:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start constructor_tail resumed ->
reached constructor_tail resumed exec_call before ->digit_workspace_before start slot ->
w2n sponge_frontier<=w2n slot ->w2n slot+8<=w2n floor ->allocated_through(w2n floor)(globals resumed) ->
memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(execution_constructor_to_validation start resumed before floor M Base Sites At Path Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & W).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before floor (w2n slot) D Root Next Arenas Floor (ex_intro _ ws (conj W (Digit ws HpW))))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves start env before floor M Base Sites E Rest Ae)as(_ & End).
rewrite(End slot Fit),(Words slot (N.le_refl _) Front Fit);apply Earlier;assumption.
Qed.
End Qb2J.

Module QbQF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qej QaSt Qau3 Qf7 Qbr Qbb Qe7 Qaa QJ Qaf Qan Qax QaV QG QeL QaM Qce Qag QT QN QU Qci Qbc Qmd QY Qcp Qdc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa0 QaPJ.
Import SourceSemantics.
Import QaVo QdU QcL Qap Qad Qae Qd6 Qfu QfC QbvL Qak QfX.
Import QaWk QbvP QaXr QZ Qa31.
Import QjX QcJ.
Lemma header_input_before_payload input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
w2n sponge_frontier<=w2n si /\ w2n si+96<=w2n pl /\digit_workspace_before start si /\
(forall x,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as <-;lia.
Qed.
Import QbpD Qdb QaP QQ Qab Qav Qao QaWk QbpH QdS Qcf Qdg QeP Qai Qau QU.
Import extra.
Theorem returning_header_input_object input ctxt s0 k en fin ret si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start payload_header_body en ->
has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists (hdr:word 64),digit_workspace_before start si0 /\w2n sponge_frontier<=w2n si0 /\w2n si0+16<=w2n hdr /\
allocated_through(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_input_before_payload input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & Digit & Keys).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply returning_payload_header_floor;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values (conj Obj Other) Front ltac:(lia) (or_intror Keys) Prior Saved Run (N.le_0_l _))).
Qed.
Import QbQE QaHl QcwE QaWl.
Theorem returned_count_before_array input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr0) ->
w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).
destruct(initialized_header_withdrawal_pair input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr & count & _ & _ & _ & Fit & _).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_withdrawal_array_apart _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & a & _ & Published & Before & Apart & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as <-.
rewrite frame_slot_offset in Fit by(pose proof(w2n_lt hdr);lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End QbQF.

Module Qb2K.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbr QaPJ QaV QeL QN QG QaA Qax QaWl QaHT Qab Qao QdX Qdb Qaf Qfg Qbc.
Import extra.
Import QaGS QdS.
Theorem reached_returned_header_input {F}(start caller:state 64 F):
code start=guest_table ->reached QG.entry_call start exec_call caller ->
exists h en ret fin,reached QG.entry_call start header_binding h /\
reached QG.entry_call start payload_header_body en /\
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) /\
reached QG.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))exec_call caller /\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct QaGS.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & h & Mark & H & Path).
pose proof(reached_selected header_bind_mark _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h exec_call caller)in Path.
destruct(reach_first _ _ _ _ Path)as[(BadEq & _)|(q & b & Edge & Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
pose proof(excluded_reach _ _ Outside payload_header_body (set_locals ls(dec_clock h)) exec_call caller Ch Safe Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as <-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_ & ->);reflexivity.
Qed.
Import Qcy QU Qb3.
Lemma execute_input_local {F}(s block:state 64 F) si:
code s=guest_table ->child_run exec_call s block_body block ->has_word s(strlit "si")si ->has_word block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & Look & Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(entry_locals _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_ & ->);reflexivity.
Qed.
End Qb2K.

Module QcwH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfK Qbik Qbq Qbc QdS Qb2I QdX QJ Qaf Qax QeL QaA Qcj QaM Qan Qfg Qao QN QT Qb3 Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition input_to_execution(p:prog 64):=forall F(s caller:state 64 F),
code s=guest_table ->reached p s exec_call caller ->
FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma input_seq p q:excludes_site Qbik.exec_marker outside_system p=true ->
keeps_local(strlit "si")p=true ->input_to_execution q ->input_to_execution(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(excluded_reach _ _ Qbik.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);exact(keeps_local_sound _ (p,s) Frame _ _ W (or_introl eq_refl))end.
Qed.
Local Lemma input_binding key sh f args q:outside_system f=true ->key<>strlit "si" ->
input_to_execution q ->input_to_execution(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Qbik.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(excluded_reach _ _ Qbik.outside_constructor _ _ _ _ (child_code _ _ _ _ C E) No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->input_to_execution q ->input_to_execution(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem execution_caller_input_slot:input_to_execution constructor_tail.
Proof.
assert(Stop:input_to_execution execute_suffix)by(intros F s caller C Path;rewrite(execute_suffix_caller s caller C Path);reflexivity).
repeat first[exact Stop|apply input_seq;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply input_binding;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End QcwH.

Module QcwI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qan QbY Qax Qb3 Qbsl Qcl Qcy.
Import QaA QE5 Qa0 QkD.
Import QaHT QaGS Qcku Qcam QbQE QG Qdg Qfu Qd6 QcL QaP Qap Qad Qaf QeL Qfg Qaa Qak Qav Qdb QaHl QaWl QkJ Qbsr.
Import SourceSemantics.
Import Qckt Qb2J QbQF Qb2K QcwH.
Lemma reached_execute_edge {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start block_body en ->
exists u,reached QG.entry_call start exec_call u /\child_run exec_call u block_body en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents QG.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls QG.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;exact(conj At Edge).
Qed.

Theorem execution_after_counted_withdrawal_header input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start block_body block ->
reached block_body block site caller ->
exists resumed before rows arr n hdr mark,
reached QG.entry_call start constructor_tail resumed /\ reached constructor_tail resumed exec_call before /\ reached exec_call before site caller /\
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
reached QG.entry_call start withdrawal_builder_tail rows /\(0<n ->descriptor_order start hdr arr) /\
sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals resumed) /\indexed_descriptor_values resumed arr mark n /\ child_run exec_call before block_body block /\
(exists en si pl,reached QG.entry_call start payload_header_body en /\has_word en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\has_word block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ To Edge) Inside)as Rest.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key)
by(exact(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En) Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before initial (pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(returning_header_input_object input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia) SiFloor);exact SiValue. }
assert(SiBefore:has_word before(strlit "si")si).
{ unfold has_word in *;rewrite(execution_caller_input_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(execute_input_local before block si (path_code _ _ (proj1 M) _ _ A) Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(returned_count_before_array input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(reached_trans _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End QcwI.

Module QbcN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qan QbY Qax Qb3 Qbsl Qcl Qcy.
Import QaA QE5 Qa0 QkD.
Import QaHT QaGS Qcku Qcam QbQE QG Qdg Qfu Qd6 QcL QaP Qap Qad Qaf QeL Qfg Qaa Qak Qav Qdb QaHl QaWl QkJ Qbsr.
Import SourceSemantics.
Import QbWf Qcan Qb2I Qc0 QeD QdH QZ QqH.
Import Qah Qdc Qe0 QCF Qbr Qbm Qbb QaV QcA Qyf QcJ.
Theorem execution_descriptor_memory_before input ctxt s0 k resumed before arr (mark:word 64) n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start constructor_tail resumed ->
reached constructor_tail resumed exec_call before ->w2n sponge_frontier<=w2n arr ->
w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->
allocated_through(w2n mark)(globals resumed) ->indexed_descriptor_values resumed arr mark n ->
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ allocated_through(w2n mark)(globals before) /\ indexed_descriptor_values before arr mark n.
Proof.
intros D start Sites At Path Front Room (bs & B & Low) Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(execution_constructor_to_validation start resumed before mark M Base Sites At Path Alloc)
as(v & V & From & Next & Arenas & Av & Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail resumed _ v (path_code _ _ (proj1 M) _ _ At) eq_refl From));exact B. }
destruct(execution_validated_memory input ctxt s0 k v before mark (w2n arr) D V Next Arenas Av (ex_intro _ bs (conj Bv Low)))
as(env & E & Rest & Ae & We).
destruct(execution_environment_preserves start env before mark M Base Sites E Rest Ae)as(A & W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad V)as(q & st & Q & R & T).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st _ v D R T)as(kk & bb & KR & BR & Order).
fold start in KR;rewrite K in KR;injection KR as <-;rewrite Bv in BR;injection BR as <-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr & len & P & L & R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(tx_length_cell arr j)=w2n arr+(16*j+8))by(unfold tx_length_cell;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import QcwI.
Theorem execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start block_body block ->
reached block_body block site caller ->
exists rows arr n hdr mark,
reached QG.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\(0<n ->descriptor_order start hdr arr) /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ allocated_through(w2n mark)(globals block) /\indexed_descriptor_values block arr mark n /\
(exists en si pl,reached QG.entry_call start payload_header_body en /\has_word en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\has_word block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(execution_after_counted_withdrawal_header input ctxt s0 k block site caller D Sites At Path)
as(resumed & before & rows & arr & n & hdr & mark & A & To & _ & Ptr & Count & Bound & Front & Room & Cap & Hit & Order & _ & Bs & Alloc & Values & Edge & Source).
destruct(execution_descriptor_memory_before input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key & Heap & Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End QbcN.

Module QddP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbG Qf9 Qacf Qfw QaG QaP QQ Qaj QJ Qaf Qa7 QdS QcD QZ Qad QT QN QU Qaa Qae Qao Qan Qdy QaWj Qck ProtectedGlobal QaC QaI QY.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition execution_factory_route(p:prog 64):=forall F(s caller:state 64 F) target args bo frame,
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
lreach p s target caller ->calls_here target(strlit "build_mpt_indexed")args ->
exists t,reached p s bal_initialization_site t /\lreach bal_initialization_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Lemma factory_route_store off val q:off<88 ->execution_factory_route q ->
execution_factory_route(Seq(Store(gas_addr(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & W & Right)]];[contradiction| |].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here)). }
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h & _ & Hi & _);apply frame_slot_offset;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(frame_below frame bo (memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(store_above s u (gas_addr(strlit "bo")off) val (bo+n2w off)%w (w2n bo) M (gas_address_eval s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below Keep Right Here)as(t & R & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.

Lemma factory_route_binding kind key sh args q:block_factory_name kind<>strlit "build_mpt_indexed" ->
execution_factory_route q ->execution_factory_route(DecCall key sh(block_factory_name kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(a & u & Edge & Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:QJ.entry_call _ _ _ _ _ _ |- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(block_factory_frame kind _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor Fits Held Run)as(Floor' & Held').
pose proof(block_factory_globals kind _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
pose proof(mapped_preserved _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in * end.
destruct(Next F resume caller target xs bo frame Map (eq_trans B Bo) Floor' Below Held' Tail Here)as(t & R & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.

Theorem execution_factories_preserve_frame:execution_factory_route output_tail.
Proof.
assert(Stop:execution_factory_route bal_initialization_site).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply factory_route_store;[vm_compute;reflexivity|]|apply(factory_route_binding BlockAllocate);[discriminate|]|apply(factory_route_binding BlockList);[discriminate|]].
Qed.
End QddP.

Module Qbev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbG Qf9 Qacf Qfw QaG QaP QQ Qaj QJ Qaf Qa7 QdS QcD QZ Qad QT QN QU Qaa Qae Qao Qan Qdy QaWj Qck ProtectedGlobal QaC QaI QY.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QddP Qab Qb3 Qaa QG QE5 Qdv QeP Qdg Qai Qamr Qa7R QgB Qay Qau Qci QaU QaA Qav Qlr Qkc.
Import SourceSemantics Parameters.

Lemma execution_output_start {F}(en caller:state 64 F) target args:
lreach block_body en target caller ->calls_here target(strlit "build_mpt_indexed")args ->
exists s,reached block_body en output_init s /\lreach output_init s target caller /\
memory s=memory en /\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & t & E & Rest)];[contradiction|].
pose proof(lchild_child _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> & _)|(q & s & E2 & More)];[contradiction|].
pose proof(lchild_child _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.

Theorem execution_frame_to_balance_init {F}(start en caller:state 64 F) target args (mark:word 64) frame:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start block_body en -> lreach block_body en target caller ->
calls_here target(strlit "build_mpt_indexed")args ->
allocated_through(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->
exists t bo,reached block_body en bal_initialization_site t /\lreach bal_initialization_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(execution_output_start _ _ _ _ Path Here)as(s & Out & Rest & Mem & G).
pose proof(reached_trans _ _ _ _ _ _ At Out)as Begin.
destruct(checked_pair_order _ M Base (live_saved_pairs_sound _ (proj1 M) Sites))as(Stand & Pair).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(a & Alloc & R1)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(u & Clear & R2)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct Floor as(h & H & Lo & Cap);rewrite <-G in H;rewrite(proj1 P)in H;injection H as <-.
destruct(initialized_output_prefix_frame s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_ & _ & Keep).
assert(Fu:holds frame(memory u))by(eapply(frame_below frame mark (memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(clearing_block_globals a u bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
assert(Au:allocated_through(w2n bo+88)(globals u))by(rewrite Gu;exists(heap_next bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(execution_factories_preserve_frame F u caller target args bo frame (mapped_preserved _ _ _ _ Clear Ma) ltac:(rewrite Gu;exact Bo) Au ltac:(intros x X;specialize(Below x X);lia) Fu R2 Here)as(t & R & T & B & Fl & Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply reached_trans;[exact Out|];eapply reached_trans;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End Qbev.

Module Qbew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbG Qf9 Qacf Qfw QaG QaP QQ Qaj QJ Qaf Qa7 QdS QcD QZ Qad QT QN QU Qaa Qae Qao Qan Qdy QaWj Qck ProtectedGlobal QaC QaI QY.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qb0 Qd3 Qay Qau Qah QiM Qab QG Qdg QeP Qai QY QaA Qkc.
Import SourceSemantics Parameters.
Theorem execution_balance_frame {F}(start s caller:state 64 F) target args bo frame:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start bal_initialization_site s ->lreach bal_initialization_site s target caller ->
calls_here target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
exists t,reached bal_initialization_site s beacon_call_site t /\lreach beacon_call_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(bal_site_arenas start s 0 M Base Prior Saved At (N.le_0_l _))as(hp & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h & H & Low & High);rewrite(proj1 P)in H;injection H as <-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & R1)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(t & Skip & R2)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Visit:reached bal_initialization_site s beacon_call_site u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_initialization entry mid hp rv Ms (proj1 P)(proj1 O) High (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)
as(buf & stop & Stop & _ & Lo & _ & Space & _ & _ & Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,entry) (proj1 Ms) _ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(frame_below frame bo (memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qbew.

Module QK9.
Import Base Classical.
Import words.
Import panSem.
Import QaG QeF Qd6 Qe0 QZ QfC QqH.
Open Scope N_scope.

Definition descriptor_prefix_assertion(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count /\(a=(arr+n2w(16*j))%w \/a=tx_length_cell arr j);
holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr /\
m(tx_length_cell arr j)=Word len /\indexed_value_range h ptr len /\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr & len & P & L & R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.




Theorem descriptor_prefix_append {F}(s t:state 64 F) arr h i ptr len:
w2n arr+16*(i+1)<=w2n h ->indexed_descriptor_values s arr h i ->
indexed_value_range h ptr len ->len<>n2w 0 ->
memory t(arr+n2w(16*i))%w=Word ptr ->memory t(tx_length_cell arr i)=Word len ->
(forall a,a<>(arr+n2w(16*i))%w ->a<>tx_length_cell arr i ->memory t a=memory s a) ->
indexed_descriptor_values t arr h (i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=tx_length_cell arr i).
assert(W:writes_within written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:disjoint_cells(cells(descriptor_prefix_assertion arr h i))written).
{ intros a(j & J & [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold tx_length_cell in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(heap_frame (descriptor_prefix_assertion arr h i) written (memory s)(memory t) W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End QK9.

Module Qa6P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcN Qbev Qbew Qb0 QK9 QaG Qfu Qad QZ Qe0 Qd6 Qf9 QaWl QaHl Qap QcJ Qaa QJ Qan Qa7 Qb3 Qdg QQ QG QaP Qak Qav Qao QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qaj Qdy Qci Qdb Qlr QY Qcy Qaa Qaf.
Import lemmas.
Lemma builder_payload_local {F}(en caller:state 64 F)site args si pl:
has_word en(strlit "si")si ->memory en si=Word pl ->lreach block_body en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->has_word caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Rest)];[contradiction|].
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X;rewrite Si in X;injection X as <-.
unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
unfold has_word;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(lreach_lkeep (strlit "pl") body st site caller eq_refl Rest)end;reflexivity.
Qed.

Definition execution_withdrawal_frame pl arr mark n:=
separating_conjunction (word_points_to(pl+n2w 56)%w (Word(n2w n))) (descriptor_prefix_assertion arr mark n).
Theorem counted_withdrawals_at_beacon input ctxt s0 k block site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists t bo pl arr n mark,reached block_body block beacon_call_site t /\lreach beacon_call_site t site caller /\
has_word caller(strlit "pl")pl /\FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
n<=2^32 /\w2n(pl+n2w 56)%w+8<=w2n arr /\w2n arr+16*n<=w2n mark /\ w2n mark<=w2n bo /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\
owned_below(execution_withdrawal_frame pl arr mark n)mark /\ holds(execution_withdrawal_frame pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller D Sites At (lreach_reached _ _ _ _ Path))
as(rows & arr & n & hdr & mark & Hit & Ptr & Count & Bound & Front & Room & Cap & Order & Key & Alloc & Values & en & si & pl & _ & _ & _ & _ & Cnt & Si & Obj & Fits).
pose proof(builder_payload_local block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
set(frame:=execution_withdrawal_frame pl arr mark n).
assert(Geometry:forall a,cells(descriptor_prefix_assertion arr mark n)a ->w2n arr<=w2n a /\w2n a+8<=w2n mark).
{ intros a(j & J & [->| ->]);unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(execution_frame_to_balance_init start block caller site args mark frame M (declaration_base _ _ _ D) Sites At Path Here Alloc Below Held)
as(mid & bo & Reach & Tail & Bo & Before & Fl & F).
destruct(execution_balance_frame start mid caller site args bo frame M (declaration_base _ _ _ D) Sites (reached_trans _ _ _ _ _ _ At Reach) Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia) F)as(t & Next & To & Bt & Ft & V).
exists t,bo,pl,arr,n,mark;split;[exact(reached_trans _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End Qa6P.

Module QbcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcN Qbev Qbew Qb0 QK9 QaG Qfu Qad QZ Qe0 Qd6 Qf9 QaWl QaHl Qap QcJ Qaa QJ Qan Qa7 Qb3 Qdg QQ QG QaP Qak Qav Qao QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qch Qcd Qck Qdz Qax QJD QIG QfC QeF Qaf Qaa QdS Qa5 QT Qav Qao.
Local Definition at_index_call(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:
forallb(excluded_entry at_index_call writer_family)(functions guestAst)=true /\
output_tail_floor_check beacon_call_site=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma three_builder_arguments {A B}(f:A->option B) x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End QbcO.

Module QLF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa7 QdS QaWj QJ Qan Qaf QN QT QkD QIG Qdy Qaa.

Fixpoint prefix_before_calls (depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=
match depth with
|O=>Some p
|S n=>match p with
|Dec _ _ _ q=>prefix_before_calls n name q
|DecCall _ _ f _ q=>if bool_decide(f=name) then None else prefix_before_calls n name q
|Seq a b=>match allcalls name a with []=>prefix_before_calls n name b|_=>None end
|_=>None end end.

Lemma prefix_before_calls_sound {F} depth name p q (s u:state 64 F) target args:
prefix_before_calls depth name p=Some q ->lreach p s target u ->calls_here target name args ->
exists mid,reached p s q mid /\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+ destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)];[contradiction|].
pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+ lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
* pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
* destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+ destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
* destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
* pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.

Example receipt_binding_before_builders:
prefix_before_calls 6 (strlit "build_mpt_indexed")(function_body guestFn_execute_block)=Some receipt_alloc.
Proof. reflexivity. Qed.
End QLF.

Module QaBU.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QkD Qb0 Qb3 Qcp QLF Qan QdS Qcy Qa1 Qaj QN Qa7 QJ QU QIG.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)block_body with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition receipt_root_allocation:=binding "rroot".
Definition bloom_allocation:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition allocated_call key size next:=DecCall(strlit key) One(strlit "alloc")[Const(n2w size)] next :prog 64.
Definition build_indexed args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:
tx_root_allocation=allocated_call "txroot" 32 (Seq(build_indexed [loc "txs";loc "ntx";loc "txroot"]) receipt_root_allocation) /\
receipt_root_allocation=allocated_call "rroot" 32 (Seq(build_indexed [loc "rcs";loc "ntx";loc "rroot"]) bloom_allocation) /\
bloom_allocation=allocated_call "bloom" 256 (Seq(discard "logs_bloom"[panLang.Load One (Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth (p:prog 64):nat:=
match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot") then O else S(tx_allocation_depth q)
|Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.




Import finite_map.
Import extra.
Import Qae QaG Qad Qaf QT Qat Qdy.
Lemma execution_output_binding {F}(s caller:state 64 F) key size tail site args hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
lreach(allocated_call key size tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,lreach(allocated_call key size tail)s tail u /\lreach tail u site caller /\
has_word u(strlit key)hp /\memory u=memory s /\heap_ptr_at u(heap_next hp(n2w size)) /\
w2n hp+w2n(n2w size:word 64)<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros C Hp Cap Path Here.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs & Ar & L & _);rewrite A in Ar;injection Ar as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & P & Space & Limit & -> & Mem & G)end.
change(heap_ptr_at s ptr)in P;unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold heap_ptr_at;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma final_call_before_withdrawals {F}(s caller:state 64 F) call tail site args:
~In args(allcalls(strlit "build_mpt_indexed")call) ->
lreach(Seq call tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u /\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & Rest)]].
- contradiction.
- exact(False_rect _ (Ex(allcalls_reach _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma lexical_route_append {F} p(s:state 64 F) q u r v:
lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End QaBU.

Module QbQG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaBU QkD Qa1 Qcy QaG Qad Qaf QN QT QJ Qa7 Qan Qae QU Qdy QdS.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem execution_index_output_stage {F}(s caller:state 64 F) key actual site args next hp frame:
let call:=build_indexed actual in let tail:=Seq call next in let root:=allocated_call key 32 tail in
code s=guest_table ->lreach root s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
~In args(allcalls(strlit "build_mpt_indexed")call) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
holds frame(memory s) ->
(forall u z,lreach root s call u ->has_word u(strlit key)hp ->heap_ptr_at u(heap_next hp(n2w 32)) ->
w2n hp+32<=w2n(heap_next hp(n2w 32)) ->w2n(heap_next hp(n2w 32))<=w2n heap_limit ->
holds frame(memory u) ->evaluate(call,u)=(None,z) ->
holds frame(memory z) /\heap_ptr_at z(heap_next hp(n2w 32))) ->
exists z,lreach root s next z /\lreach next z site caller /\holds frame(memory z) /\
heap_ptr_at z(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32)) /\w2n(heap_next hp(n2w 32))<=w2n heap_limit.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(execution_output_binding s caller key 32 tail site args hp C Hp Cap Path Here)as(u & Step & Rest & Out & Mem & H & Room & Limit).
destruct(final_call_before_withdrawals u caller call next site args Apart Rest Here)as(z & Run & Edge & Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept & Hafter).
exists z;split;[exact(lexical_route_append _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End QbQG.

Module QbQH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaBU QbQG QkD Qb3 Qa1 Qcy QaG Qad Qaf QN QT QJ Qa7 Qan Qae QU Qdy QdS QIG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_two_roots_before_bloom {F}(block s caller:state 64 F)site args hp frame:
code block=guest_table ->lreach block_body block tx_root_allocation s ->lreach tx_root_allocation s site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Some args=List.nth_error execute_builder_args 2 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->holds frame(memory s) ->
(forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)] in
(Some actual=List.nth_error execute_builder_args 0 \/Some actual=List.nth_error execute_builder_args 1) ->
lreach block_body block(build_indexed actual)u ->has_word u(strlit key)dest ->heap_ptr_at u mark ->
w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n heap_limit ->
holds frame(memory u) ->evaluate(build_indexed actual,u)=(None,z) ->
holds frame(memory z) /\heap_ptr_at z mark) ->
exists b top,lreach block_body block bloom_allocation b /\lreach bloom_allocation b site caller /\
heap_ptr_at b top /\w2n hp+64<=w2n top /\w2n top<=w2n heap_limit /\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx & Rc & _).
assert(C0:=lreach_code _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(execution_index_output_stage s caller "txroot" [loc "txs";loc "ntx";loc "txroot"] site args receipt_root_allocation hp frame C0 Trail Here
ltac:(injection Which as ->;cbn;intros [Eq|[]];discriminate Eq) Hp Bound Held
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(lexical_route_append _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(r & Step & Rest & Fr & Hr & Grow & Cap).
pose proof(lexical_route_append _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=lreach_code _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(execution_index_output_stage r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"] site args bloom_allocation _ frame Cr Rest Here
ltac:(injection Which as ->;cbn;intros [Eq|[]];discriminate Eq) Hr Cap Fr
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(lexical_route_append _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(b & StepB & RestB & Fb & Hb & GrowB & CapB).
exists b,(heap_next(heap_next hp(n2w 32))(n2w 32));split;[exact(lexical_route_append _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End QbQH.

Module QddQ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QFf Qagx Qaqc Qaoi.
Import QcL Qau3 Qyf Qap Qb9 QaD Qaj QQ Qbp Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdG Qazs Qwg Qax3 QcS Qes QayW QJD QdT QbW QaA QaU Qhl.
Local Opaque guestAst guest_table evaluate.
Import QaMs QaNi QFR QsQ QuU Qtq.
Import QbP Qad Qat QaRs QfB QaLS QaI.
Import QaQB QaVm Qzg.
Import Qko Qci Qai7 QVh QcA Qau Qj6.
Import QaUy QaVn.
Import QaWf Qac4 QPN QaYQ QaXk QaXl Qa2I QHM.
Import Qa1s QaHk Qk8 QhN QdT Qao ProtectedGlobal QaW.
Import QbvF QbLq.
Definition encoding_heap_scratch {F}(s:state 64 F)(hdr:word 64):=
exists hp,heap_ptr_at s hp /\ w2n hdr<=w2n hp /\ w2n hp<=w2n heap_limit /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Lemma encoding_heap_scratch_globals {F}(s t:state 64 F)hdr:
globals t=globals s ->encoding_heap_scratch s hdr ->encoding_heap_scratch t hdr.
Proof. unfold encoding_heap_scratch,heap_ptr_at,keccak_scratch_layout;intros ->;auto. Qed.
Lemma fill_keeps_heap_scratch {F}(s t:state 64 F)hdr ret:
mapped s ->encoding_heap_scratch s hdr ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->encoding_heap_scratch t hdr.
Proof.
intros M (hp & Hp & Low & Fit & St & Pad & A & P & H & H2) E.
assert(Floor:allocated_through(w2n hdr)(globals s))by(exists hp;auto).
destruct(credit_check_sound _ (unrelated_heap_floor _) _ (fill_floor_sound _) _ fill_floor_checked s t _ M Floor E Logic.I)as(next & Next & L & Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);exact St.
- rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);exact Pad.
Qed.

Theorem returning_node_encoding_heap_scratch {F} root(start s t:state 64 F)hp hdr node ret:
mapped start ->typed_root_runtime root start ->reached root start(function_body guestFn_node_rlp)s ->
heap_ptr_at s hp -> w2n hdr<=w2n hp ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\encoding_heap_scratch t hdr.
Proof.
intros M (Runtime & _) At Hp Low Nd E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
destruct(Runtime s hp At Hp)as(Cap & Layout).
assert(Initial:encoding_heap_scratch s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_ & G & _)|(en & z & rv & Ent & _ & Same & _ & Run & _ & G & _)].
- exact(encoding_heap_scratch_globals s t hdr G Initial).
- apply(encoding_heap_scratch_globals z t hdr G).
eapply fill_keeps_heap_scratch;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(encoding_heap_scratch_globals s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End QddQ.

Module QddR.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QFf Qagx Qaqc Qaoi.
Import QcL Qau3 Qyf Qap Qb9 QaD Qaj QQ Qbp Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdG Qazs Qwg Qax3 QcS Qes QayW QJD QdT QbW QaA QaU Qhl.
Local Opaque guestAst guest_table evaluate.
Import QaMs QHM QFR QsQ.
Import QaXl Qbga QcA Qj6 Qau QaWf Qao Qac4 QPN.

Import Qzg QbLq QaNi QaQB QadX Qlx QaVn.
Import Qb2y QaOU.
Import QddQ Qcwj Qcae.
Theorem execution_uncached_digest_prefix_frame {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start node_hash_uncached s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(node_rlp_prefix_frame root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_ & _ & _ & Hp0 & _ & _ & Floor & _).
destruct(returning_node_encoding_heap_scratch root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia) N Run)
as(ptr & len & -> & next & Hp & Base & Cap & Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(allocate_digest_prefix_frame after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite (K addr Lo Top);apply First;assumption.
Qed.
Theorem execution_node_hash_prefix_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(encoding_prefix_frame en last hdr);apply(execution_uncached_digest_prefix_frame root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;intros a _ _;reflexivity.
Qed.
Theorem execution_nonempty_root_output_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:encoding_prefix_frame en z hdr).
{ exact(execution_node_hash_prefix_frame root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(QdG.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem execution_index_root_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start(function_body guestFn_mpt_root)s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At (hp & root & live & kinds & Pool & Data & Cell & Valid) H O Fit E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G & Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(execution_nonempty_root_output_frame origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem execution_index_tail_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start index_root_tail s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(execution_index_root_output_frame origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QddR.

Module QddS.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QFf Qagx Qaqc Qaoi.
Import QaXj QbQ.
Import Qbgb Q8g QcL.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import QcM.
Import QbvE Qa86 QTZ QHM.
Import QaPI QbVY Qbh5 Qai.

Import Qfu Qav Qak Qad QaL QaXo QfC Qbzd QbcK Qd6 QeF QadX QaXn Qaja Qtq QdQ.
Import QaOU Qagx QQ.
Import Qa6O QaG.
Theorem execution_index_loop_frame {F}(start head t:state 64 F)mark arr n frame:
mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->
reached QG.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
holds frame(memory head) ->
(forall s u i,reached QG.entry_call start trie_row s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w i) ->i<n ->indexed_descriptor_values s arr mark n ->
holds frame(memory s) ->evaluate(trie_row,s)=(None,u) ->holds frame(memory u)) ->
evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark /\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
holds frame(memory s) ->evaluate(index_loop,s)=(None,t) ->typed_root_handle t mark /\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(installed_index_workspace start (dec_clock s) trie_row M Base eq_refl Row)as(key & K & Kr & _).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key (conj Kr(Order ltac:(lia) key K))) B)as(Tu & Vu).
pose proof(RowFrame (dec_clock s) u (w2n ix) Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:has_word u(strlit "m")mark)by(unfold has_word;rewrite(framed_sound(strlit "m")trie_row eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Hm Initial Arr Count V Held Loop).
Qed.
End QddS.

Module QddT.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QbVV Qfs Qbgb QcL Qab Qak QG QaP Qav Qx0 Qaoi.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qby8 QcA Qau Qaz9 Qao.
Import Qa86 QbvD QbGJ QHM QTZ Q8g QaZ QbQ.
Local Opaque guestAst guest_table evaluate.
Import Qb9O Qbh5 Qai QbvE.

Import QbCR Qbeq QcjL QeF QaOU Qd6 Qb9M Qagx QbcK Qbgb.
Import QaPI QaXo Qes QaKv QbCS Qb2l.
Import Qa31 QcOs QcwF Qbgi.
Theorem execution_row_keeps_pair input ctxt s0 k row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start trie_row row ->typed_root_handle row h ->has_word row(strlit "m")h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->remembered_pair row slot first second ->
evaluate(trie_row,row)=(None,t) ->remembered_pair t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Wst:remembered_pair st slot first second)by(apply(index_encoder_keeps_pair row st key (n2w i) slot first second (path_code _ _(proj1 M)_ _ Seen) Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
pose proof(separated_descriptor_setter (pair_check:=exact_pair first second) start M Base (execution_internal_index_insertion start))as Effect.
destruct(Effect (set_locals ls(dec_clock st)) mid h slot 1 ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good
(proj1(remember_as_descriptor st slot h first second)Wst) ltac:(lia) Ord Call)as(_ & After).
exact(proj2(remember_as_descriptor mid slot h first second)After).
Qed.
End QddT.

Module QddU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QddS QddT Qbgi QaG Qa31 Qa6O Qagx QcJ QT QU Qac4 QPN QaPI QeF Qd6 QaOU QG QQ QN QJ Qak Qav Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_trie_loop_preserves_earlier_words input ctxt s0 k head t mark arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
(forall a,cells frame a ->w2n a+16<=w2n mark /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->
holds frame(memory head) ->evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark /\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
apply(execution_index_loop_frame start head t mark arr n frame M Base (initialized_execution_index_rows input ctxt s0 k D) Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(installed_index_workspace start row trie_row M Base eq_refl Row)as(key & K & Kr & _).
apply(holds_local frame (memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit & Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(execution_row_keeps_pair input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr
(Order ltac:(lia) key K) (Low key K) Fit (conj P S) Run)).
Qed.
End QddU.

Module QddV.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 QFf Qagx Qaqc Qaoi.
Import QcL Qau3 Qyf Qap Qb9 QaD Qaj QQ Qbp Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdG Qazs Qwg Qax3 QcS Qes QayW QJD QdT QbW QaA QaU Qhl.
Local Opaque guestAst guest_table evaluate.
Import QaMs QaNi QFR QsQ QuU Qtq.
Import QbP Qat QaRs QfB QaLS QaI.
Import QaQB QaVm.
Import Qko Qci Qai7 QVh QcA Qau Qj6.
Import QaUy QaVn.
Import QaWf Qac4 QPN QaXk QaXl Qa2I.
Import Qzg Qao Qa1s QaXn QaPI QHM Qagx QafH Qad Qmh Qc2.


Import QaXo QaOU QbLq Qdv QaYQ Qai QfH.
Import Qa31 QcN0 Qcwj Qb2y QbcK QfC Qfu QbCR QbQa QfX QbCS.
Import QddR QddU QJN QaG.
Theorem execution_builder_preserves_earlier_frame input ctxt s0 k s t mark dst lower ret arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
indexed_descriptor_call s mark arr n ->(0<n ->start_key_before start arr) ->
w2n mark<=w2n heap_limit ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\ w2n a+16<=w2n mark /\
start_key_before start a /\ (w2n a+8<=w2n dst \/ w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M B (reached_trans _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(function_body guestFn_build_mpt_indexed)s index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key [<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_ & Arr0 & N0 & Bound & Size & V0).
destruct(matched_descriptor_entry s head mark arr n (conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0))))) Keys Old)as(Ah & Nh & Vh).
assert(Hm:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark)by(apply join_indexed_root_fields;[exact(empty_index_path_graph u mark Owned)|exact(empty_index_root_fields head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame (memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_ & Small & _);lia. }
destruct(execution_trie_loop_preserves_earlier_words input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order
ltac:(intros a Cell;destruct(Cells a Cell)as(_ & Small & KeyBefore & _);exact(conj Small KeyBefore)) HeldHead Loop)as(Tree & HeldPost).
assert(Handle:has_word post(strlit "m")mark)by(unfold has_word;rewrite(framed_sound (strlit "m") index_loop eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:digest_output_frame post final mark dst).
{ apply(execution_index_tail_output_frame index_root_tail post post final mark mark dst mark ret (path_mapped _ _ _ _ M Post) (N.le_refl _) (timed_typed_root_runtime start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) Tree Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame (memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base & Small & _ & Apart);apply EndFrame;try assumption;lia.
Qed.
End QddV.

Module QbLI.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import QN.
Lemma mapped_call_signature {F}(s:state 64 F) f (vs:list(panSem.v 64)) ps fn sh b ls rt:
code s=guest_table ->FLOOKUP guest_table f=Some(ps,(fn,sh)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->
b=fn /\ls=FEMPTY |++ list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate L].
Qed.
End QbLI.

Module Qbkt.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QddV QJN QfC Qaf QN QT QJ QU QdS Qau QcA Qbgc Qad QaG QG QQ Qdg QeP Qav Qao Qa1 Qap Qak Qai QIG Qan Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QbLI.
Local Lemma mapped_last_word {A B}(f:A->option B)x y z c vs:
f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.

Theorem execution_discard_builder_frame input ctxt s0 k s t x y out dst hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->let args:=[x;y;Var Local out] in
reached QG.entry_call start(discard "build_mpt_indexed" args)s ->
(forall ls, QJ.entry_call s(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
execution_index_inputs start(set_locals ls(dec_clock s))) ->
has_word s out dst ->heap_ptr_at s hp ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+16<=w2n hp /\
start_key_before start a /\ (w2n a+8<=w2n dst \/ w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
destruct(checked_pair_order _ M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
destruct(mapped_last_word (eval s) x y (Var Local out) _ _ Out A)as(v & w & ->).
assert(E:QJ.entry_call s(strlit "build_mpt_indexed")args body ls rt)
by(exists[v;w;ValWord dst];exact(conj A(conj Look(returned_discard_has_clock _ _ _ _ Run)))).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Inputs _ E)as(mark & arr & n & Call & Order & Cap).
pose proof(proj1 Call)as H;change(heap_ptr_at s mark)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(At:reached QG.entry_call start(function_body guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(indexed_builder_restores_heap entry z hp val C Hp Body)].
exact(execution_builder_preserves_earlier_frame input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body (N.le_0_l _)).
Qed.
End Qbkt.

Module QaEh.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Definition finish_list_tail :=
match function_body guestFn_rlp_finish_list with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import QcNl Q6J Q9f QaU.
Theorem finish_list_reserved_tail {F}(s t:state 64 F) dst h n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "hl")(n2w h) ->
has_word s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(h+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence copy _ _ _ _ eq_refl E) as(u & Copy & R).
destruct(returning_sequence header _ _ _ _ eq_refl R) as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w)) by
(unfold finish_copy_dst;cbn [eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h) by (apply frame_slot_offset;lia).
destruct(Qfo.copy_call_range s u finish_copy_dst finish_copy_source (loc "payload") _ n (proj1 M) A P
ltac:(lia) ltac:(lia) Copy) as(Lu & W).
assert(Gu:globals u=globals s) by(exact(globals_check_sound _ copy_globals_env copy eq_refl s u _ (proj1 M) Copy)).
pose proof(mapped_preserved _ _ _ _ Copy M) as Mu.
destruct(ordinary_call_exit _ _ _ _ _ Header Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(returning_list_header entry z dst val (proj1 Mu) eq_refl ltac:(lia) Call) as(k & K & _ & Gz & Z) end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn [eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64 (n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by (cbn [set_locals dec_clock] in *;lia);apply W;lia]].
Qed.

Theorem finish_list_reserved_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_end")(dst+n2w(9+n))%w ->
w2n dst+9+n+32<dimword 64 ->evaluate(function_body guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width(n2w n)+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & V & E & ->).
cbn [eval OPT_MMAP] in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v) in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s) in E.
assert(Pay:has_word st(strlit "payload")(n2w n)) by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(measure_list_continuation st z (n2w n) finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(Ds:has_word entry(strlit "dst")dst) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:has_word entry(strlit "hl")(n2w(header_width(n2w n)))) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:has_word entry(strlit "payload")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(finish_list_reserved_tail entry fin dst _ n ret Me Ds H Pn (header_width_bounds _) Fit Tail) as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QaEh.

Module QaDK.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.
Import QaBS.
Import Q9f QaEh Q6J QaZ QGx QUv.
Definition older_words {F}(s t:state 64 F) floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma receipt_finish_call {F}(s u:state 64 F) a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(width_call(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,has_word u(strlit "w")(n2w size) /\1<=size /\w2n dst+size<=w2n endp /\
globals u=globals s /\older_words s u (w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite A,B in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:has_word entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry z dst n val M D E ltac:(lia) Run)as(-> & G & Mem).
pose proof(header_width_bounds(n2w n))as Size.
exists(header_width(n2w n)+n);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaDK.

Module QaFm.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.
Import QaDK QaBS.
Lemma receipt_data_call {F} (s u:state 64 F) dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,has_word u(strlit "w")(n2w bytes) /\1<=bytes /\w2n p+bytes<=string_frontier p /\
globals u=globals s /\older_words s u (w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end;cbn in *;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")n)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(completed_bytes_output entry z p n val M Base Nn Fit Run)as(k & Lo & Bound & -> & G & Mem).
exists k;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaFm.

Module QcOu.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.
Import QaBS.
Lemma receipt_fixed_call {F} (s u:state 64 F) dest src width p:
mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->
has_word u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31 /\
globals u=globals s /\unchanged_around_bytes s u (w2n p)(1+width) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(access_string_output entry z p _ val M Base Nn ltac:(rewrite Id;exact Width) Fit Run)as(R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) ;congruence.
Qed.
End QcOu.

Module QaFn.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.
Import QaBS.
Import QaZ QcOu Qgz Qsh.
Definition log_entry_body:=match first_loop(function_body guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition topic_source:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition topic_write:=width_call(strlit "rlp_encode_bytes")[loc "t";topic_source;Const(n2w 32)].
Definition topic_step:=Seq topic_write(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition topic_guard:=Cmp asm.Less(loc "j")(loc "nt").


Definition topic_cursor {F}(start s:state 64 F) base limit:=
mapped s /\ exists ptr,has_word s(strlit "t")ptr /\ base<=w2n ptr<=limit /\
globals s=globals start /\(forall a,w2n a+8<=base ->memory s a=memory start a) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma written_topic_cursor {F}(start s u:state 64 F) base limit:
heapEnd+31<=limit ->limit+128<dimword 64 ->topic_cursor start s base limit ->
evaluate(topic_step,s)=(None,u) ->topic_cursor start u base limit.
Proof.
intros Max Fit (M & p & P & Bound & G & Mem & Local) Run.
destruct(seq_done _ _ _ _ Run)as(x & Call & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Advance & Inc).
destruct(receipt_fixed_call s x (loc "t") topic_source 32 p M P ltac:(lia) ltac:(lia) Call)as(W & End & Gx & Writes & Kept).
assert(Px:has_word x(strlit "t")p)by(unfold has_word;rewrite Kept by discriminate;exact P).
destruct(assignment_state _ _ _ _ Advance)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Inc)as(z & _ & ->).
split;[exact(mapped_preserved _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem completed_log_topics {F}(s t:state 64 F) p limit:
mapped s ->has_word s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->
evaluate(While topic_guard topic_step,s)=(None,t) ->topic_cursor s t (w2n p) limit.
Proof.
intros M P Bound Max Fit;apply(normal_while_invariant(fun u=>topic_cursor s u (w2n p) limit) topic_guard topic_step).
- reflexivity.
- intros;assumption.
- intros; eapply written_topic_cursor;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End QaFn.

Module QaxE.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.
Import QaBS.
Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz QaFn.
Definition copy_width k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma copy_width_effect {F} k src(s t:state 64 F) p n:has_word s(strlit src)p ->
has_word s(strlit "w")(n2w n) ->evaluate(copy_width k src,s)=(None,t) ->
t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(assignment_state _ _ _ _ E)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-;reflexivity.
Qed.
Definition log_field n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition finish_at a b:=width_call(strlit "rlp_finish_list")[loc a;loc b].
Definition log_data:=width_call(strlit "rlp_encode_bytes")[loc "r";log_field 24;log_field 32].
Definition finish_log_row:=Seq(finish_at "tstart" "t")(Seq(copy_width "r" "tstart")
(Seq log_data(Seq(copy_width "r" "r")(Seq(finish_at "q" "r")(Seq(copy_width "q" "q")
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint after_loop(p:prog 64):option(prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>after_loop q
|Seq(While _ _) q=>Some q
|Seq _ q=>after_loop q|_=>None end.


Theorem finished_log_row {F}(s t:state 64 F) row topics endp:
mapped s ->has_word s(strlit "q")row ->has_word s(strlit "tstart")topics ->has_word s(strlit "t")endp ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->
evaluate(finish_log_row,s)=(None,t) ->
exists q,has_word t(strlit "q")q /\w2n row<=w2n q<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(seq_done _ _ _ _ Run)as(a & Finish & Tail);destruct(seq_done _ _ _ _ Tail)as(b & Inc & Tail2).
destruct(receipt_finish_call s a (loc "tstart")(loc "t") topics endp M T E R1 ltac:(lia) Finish)as(n & Wa & N & End & Ga & A & La).
assert(Ta:has_word a(strlit "tstart")topics)by(unfold has_word;rewrite La by discriminate;exact T).
pose proof(copy_width_effect "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in *.
assert(B:has_word b(strlit "r")pa)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply frame_slot_offset;lia).
assert(Qb:has_word b(strlit "q")row)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(seq_done _ _ _ _ Tail2)as(c & Data & Tail3);destruct(seq_done _ _ _ _ Tail3)as(d & Inc2 & Tail4).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Finish M).
destruct(receipt_data_call b c (loc "r")(log_field 24)(log_field 32) pa Ma B ltac:(lia) Data)as(k & Wc & K & Bound & Gc & C & Lc).
unfold string_frontier in Bound.
assert(Rc:has_word c(strlit "r")pa)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in *.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply frame_slot_offset;lia).
assert(Rd:has_word d(strlit "r")pc)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:has_word d(strlit "q")row)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(seq_done _ _ _ _ Tail4)as(e & Compact & Tail5);destruct(seq_done _ _ _ _ Tail5)as(f & Inc3 & Inc4).
destruct(receipt_finish_call d e (loc "q")(loc "r") row pc (mapped_preserved _ _ _ _ Data Ma) Qd Rd ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Qe:has_word e(strlit "q")row)by(unfold has_word;rewrite Le by discriminate;exact Qd).
pose proof(copy_width_effect "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(assignment_state _ _ _ _ Inc4)as(z & _ & ->).
exists(row+n2w h)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End QaxE.

Module QaGp.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Theorem completed_log_row {F}(s t:state 64 F) q:
mapped s ->has_word s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(log_entry_body,s)=(None,t) ->
exists next,has_word t(strlit "q")next /\w2n q<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Run)as(logval & z & _ & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(r & z1 & Read & Run2 & ->).
set(u:=set_var(strlit "log")logval s)in *.
assert(Qu:has_word u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(increment_eval _ _ _ _ Qu)in Read;injection Read as <-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in *.
assert(R:w2n r=w2n q+9)by(unfold r;apply frame_slot_offset;lia).
destruct(normal_bind _ _ _ _ _ _ _ Run2)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & Tail & ->).
change(OPT_MMAP(eval b)[loc "r";log_field 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:has_word b(strlit "r")r)by(unfold b;at_words).
cbn [OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(log_field 0))as[src|]in Args;[|discriminate Args];injection Args as <-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with (code b) in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")r)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_string_output entry mid r (n2w 20) val M D Nn ltac:(change(9<=20<=55);lia) ltac:(lia) Call)as(Val & Fit & G & W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in *.
destruct(seq_done _ _ _ _ Tail)as(d & Advance & Decl).
assert(Rc:has_word c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:has_word c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(copy_width_effect "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in *.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply frame_slot_offset;lia).
destruct(normal_decl _ _ _ _ _ _ Decl)as(v & z2 & V & Decl2 & ->);assert(Vr:has_word d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as <-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in *.
destruct(normal_decl _ _ _ _ _ _ Decl2)as(v & z3 & V & Decl3 & ->).
assert(Re:has_word e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(increment_eval _ _ _ _ Re)in V;injection V as <-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in *.
destruct(normal_decl _ _ _ _ _ _ Decl3)as(nt & z4 & _ & Decl4 & ->).
destruct(normal_decl _ _ _ _ _ _ Decl4)as(j & z5 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq(While topic_guard topic_step)finish_log_row,head)=(None,z5))in Both.
destruct(seq_done _ _ _ _ Both)as(v & Loop & Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply frame_slot_offset;lia).
assert(Hp:has_word head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:has_word head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:has_word head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Call M).
destruct(completed_log_topics head v ptr (heapEnd+40) Mh Hp ltac:(lia) ltac:(lia) ltac:(lia) Loop)
as(Mv & endp & End & Interval & Gv & Mem & Local).
assert(Qv:has_word v(strlit "q")q)by(unfold has_word;rewrite Local by discriminate;exact Hq).
assert(Tv:has_word v(strlit "tstart")ts)by(unfold has_word;rewrite Local by discriminate;exact Ht).
destruct(finished_log_row v z5 q ts endp Mv Qv Tv End ltac:(lia) ltac:(lia) ltac:(lia) Finish)as(next & Result & Bound & Gz & Old).
exists next;split;[repeat (apply leave_word;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End QaGp.

Module QaQC.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Definition bloom_bits:=match first_loop(function_body guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_guard:=Cmp asm.Less(loc "idx")(Const(n2w 6)).


Lemma bloom_bit_frame {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(bloom_bits,s)=(None,t) ->has_word t(strlit "bloom")bloom /\older_words s t (w2n bloom).
Proof.
intros B Fit Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(bit & z & _ & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(index & z1 & _ & Run2 & ->).
destruct(normal_decl _ _ _ _ _ _ Run2)as(byte & z2 & Shift & Run3 & ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in * end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn [eval loc]in Shift;unfold u in Shift;cbn [set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as <-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(normal_decl _ _ _ _ _ _ Run3)as(bv & z3 & _ & Stage & ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_done _ _ _ _ Stage)as(a & Store & Advance);destruct(assignment_state _ _ _ _ Advance)as(v & _ & ->).
assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:has_word head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn [eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ _ _ _ (w2n bloom+w2n offset) 1 Addr ltac:(lia) Store)as(L & _ & W).
split;[repeat (apply leave_word;[discriminate|]);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem bloom_loop_frame {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->older_words s t (w2n bloom).
Proof.
intros B Fit Run;assert(Inv:has_word t(strlit "bloom")bloom /\older_words s t (w2n bloom)).
{ refine(normal_while_invariant(fun u=>has_word u(strlit "bloom")bloom /\older_words s u (w2n bloom)) bloom_guard bloom_bits eq_refl (fun _ H=>H) _ s t _ Run).
- intros u v(U & Old) E;destruct(bloom_bit_frame u v bloom U Fit E)as(V & W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End QaQC.

Module QaSv.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Definition bloom_digest_call := discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma bloom_digest_frame {F}(s t:state 64 F) st pad front dst n:
mapped s ->keccak_scratch_layout s st pad front ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(bloom_digest_call,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M (St & Pad & Al & Ap & Sp & Pf) Nn Out Fit Room Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry z st pad dst n val (proj1 M) St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia) ltac:(pose proof(w2n_lt front);lia) Room Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem add_to_bloom_frame {F}(s t:state 64 F) hp bloom st pad front n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "n")(n2w n) ->n<dimword 64 ->has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(hash_mark_binding _ _ _ hp ret M Heap Run)as(b & fin & Mb & Lb & Data & Alloc & End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Gb;exact Heap).
destruct(exact_allocate_binding b fin (strlit "h")(Const(n2w 32)) _ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & last & Mc & Lc & Mem & Hc & Room & Top & Body & Last & _ & Gc).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Nc:has_word c(strlit "n")(n2w n))by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:has_word c(strlit "bloom")bloom)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:has_word c(strlit "h")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(bloom_digest_frame c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in *;pose proof(w2n_lt heap_limit);lia) Hash)as W.
assert(Bu:has_word u(strlit "bloom")bloom)by(unfold has_word;rewrite(framed_sound(strlit "bloom")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->).
set(head:=set_var(strlit "idx")idx u)in *;assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Release & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
pose proof(release_mark_memory v e (proj1 Mv) Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(bloom_loop_frame head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End QaSv.

Module QaTx.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Lemma stored_bloom_mark {F}(s t:state 64 F) hp:has_word s(strlit "mark")hp ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->has_word t(strlit "mark")hp.
Proof.
intros H;apply(normal_while_invariant(fun u=>has_word u(strlit "mark")hp) bloom_guard bloom_bits eq_refl (fun _ I=>I));[|exact H].
intros u v U E;pose proof(counter_effect_sound(strlit "mark")bloom_bits 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn [effect_post]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem add_to_bloom_restores_heap {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t hp.
Proof.
intros M H Fit Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & Args & Look & Mark & Alloc & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn [evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold heap_ptr_at in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mk:has_word b(strlit "mark")hp)by(unfold b;at_words).
destruct(exact_allocate_binding b last (strlit "h")(Const(n2w 32)) _ 32 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & fin & Mc & Lc & _ & _ & _ & _ & Body & _ & G & _).
assert(Kc:has_word c(strlit "mark")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Ku:has_word u(strlit "mark")hp)by(unfold has_word;rewrite(framed_sound(strlit "mark")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->);set(head:=set_var(strlit "idx")idx u)in *.
assert(Kh:has_word head(strlit "mark")hp)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Rel & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
destruct(release_mark_effect v e hp (proj1 Mv)(stored_bloom_mark head v hp Kh Loop) Rel)as(_ & _ & Store).
pose proof(return_state _ _ _ _ R)as ->;unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma returned_bloom_sponge {F}(s t:state 64 F) st pad front ret:code s=guest_table ->
keccak_scratch_layout s st pad front ->evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
keccak_scratch_layout t st pad front.
Proof.
intros C (St & Pad & Bounds) Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A & B).
pose proof(run_keeps_key _ _ A (function_body guestFn_add_to_bloom,s) C eq_refl _ _ Run)as S.
pose proof(run_keeps_key _ _ B (function_body guestFn_add_to_bloom,s) C eq_refl _ _ Run)as P.
unfold keccak_scratch_layout;rewrite S,P;auto.
Qed.
End QaTx.

Module Qapg.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n heap_limit.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv (s:state 64 F):=mapped s /\has_word s(strlit "out")out /\heap_ptr_at s hp /\
keccak_scratch_layout s st pad front /\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(leave_local s t k).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[apply leave_word;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & _ & Tail & ->);apply bloom_leave;[exact K|apply(Step _ _ (bloom_set _ _ _ K Inv) Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(seq_done _ _ _ _ Run)as(u & A & B);exact(Q _ _ (P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(normal_while_invariant bloom_inv g p Safe (fun _ H=>H) Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(assignment_state _ _ _ _ Run)as(v & _ & ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t (M & O & H & S & W) Call;pose proof(mapped_preserved _ _ _ _ Call M)as Mt.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(function_body guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(B:has_word entry(strlit "bloom")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(add_to_bloom_restores_heap entry z hp val M H Hi Run)|split;[exact(returned_bloom_sponge entry z st pad front val (proj1 M) S Run)|]]]].
exact(eq_trans(add_to_bloom_frame entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(function_body guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn [first_loop function_body guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem logs_bloom_frame {F}(s t:state 64 F) hp out st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(function_body guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(returning_sequence(dynamic_clear(loc "out")(Const(n2w 256))) _ _ _ _ eq_refl Run)as(u & Clear & Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i & z2 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_return_after bloom_rows _ head z2 ret (fun a b w E=>byte_flow_sound bloom_rows eq_refl a b _ E) Both)as(v & Loop & Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Bh:has_word head(strlit "out")out)by(unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:heap_ptr_at head hp)by(change(heap_ptr_at u hp);unfold heap_ptr_at;rewrite G;exact H).
assert(Sh:keccak_scratch_layout head st pad front)by(change(keccak_scratch_layout u st pad front);unfold keccak_scratch_layout;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qapg.

Module QbWg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QhN.
Import QaG Qau QcA Qcy Qa1.
Definition bloom_call_site(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma bloom_excluded:forallb(excluded_entry bloom_call_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_bloom {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site bloom_call_site early_calls a=true ->bloom_call_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ bloom_excluded _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem reached_bloom_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
bloom_call_site p=true ->reached QG.entry_call s p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_bloom first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_bloom sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_bloom sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End QbWg.

Module QbWh.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QaO QcC Qcv.
Import Qe6 QgY Qot Qbi.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa Qad Qae QrF QGH QhO Qf2 QuY Qn8.
Import alignment.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QhN.
Import Qapg QaG Qau QcA Qcy Qa1.
Import QbWg Qab.
Import QbLI.
Theorem execution_bloom_frame {F}(start s t:state 64 F) expr out hp frame:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->
has_word s(strlit "bloom")out ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n out<=heapEnd ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp /\w2n a+8<=w2n out) ->
holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->
holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reached_bloom_layout start s (discard "logs_bloom"[expr;loc "bloom"]) M Base eq_refl At)as Scratch.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame (memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High & Low & Before);exact(logs_bloom_frame entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End QbWh.

Module QddW.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QkD Qb0 Qb3 Qcp QLF Qan QdS Qcy Qa1 Qaj QN Qa7 QJ QU QIG.
Open Scope N_scope.
Import extra.
Import QaBU Qae Qaf QT Qat Qdy.
Local Definition wroot_body:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition wroot_tail:=match wroot_body with Seq _ q=>q|_=>Skip end.
Local Definition wroot_args:=List.nth 2 execute_builder_args [].
Local Example actual_withdrawal_output:
withdrawal_root_allocation=allocated_call "wroot" 32 (Seq(build_indexed wroot_args) wroot_tail) /\
allcalls(strlit "build_mpt_indexed")wroot_tail=[].
Proof. split;reflexivity. Qed.

Theorem execution_last_output_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach withdrawal_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End QddW.

Module QbQI.
Import Qaa.
Import Base Classical.
Import words.

Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWh QaBU QddW Qa1 Qcy QaG Qad Qaf QN QT QJ Qa7 Qan Qae QQ QG Qap Qak QU Qab Qdy.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem bloom_allocation_to_withdrawal_builder {F}(start s caller:state 64 F)site args hp frame:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start bloom_allocation s ->
lreach bloom_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct final_execution_builder_shapes as(_ & _ & Shape).
rewrite Shape in Path,At.
destruct(execution_output_binding s caller "bloom" 256 _ site args hp C Hp Bound Path Here)
as(u & Step & Rest & Out & Mem & H & Room & Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(final_call_before_withdrawals u caller call withdrawal_root_allocation site args
ltac:(change(~In args []);auto) Rest Here)as(z & Bloom & Next & To).
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Step))as A.
assert(B:reached QG.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(execution_bloom_frame start u z expr hp (heap_next hp(n2w 256)) frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front & Old);repeat split;try assumption;lia. }
rewrite(execution_last_output_memory z caller site args (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ A) Next) To Here);exact HeldZ.
Qed.
End QbQI.

Module QaFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qa0 Qbm QdV QaO QbA Qws QdQ QkJ.
Open Scope N_scope.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae.
Import QbG Qdb Qci.
Import QaA QfL QaHT QaAb Qb6 QdC Qbu.
Import QfK QaOW QaHm Qara.
Import QaZ Qcp QaL Qeo Qag Qce Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q00 QaN8 QbT QaNk QgQ QbP Qab QbW.
Import extra.
Import Qax3 QEQ QdG.
Import Qbx Qj6 QaM Qaj Qc2.
Import QbCX QbLB Qes Qao Qat Qad QayW QaO.
Import QdL QeX Qaf Qac Qjj QbQn.
Import Q2L.
Import Qb2u Qfr.
Import ProtectedGlobal QaW.
Import Qaa Qb2v Qcj3 QCK.
 
Definition counted_layout {F}(s:state 64 F) si pl frontier:=exists hp fp sp st pad,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\keccak_scratch_layout s st pad frontier /\
w2n frontier<=w2n si /\w2n si+8<=w2n hp /\memory s si=panSem.Word pl /\
w2n frontier<=w2n(pl+n2w 40)%w /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.
Lemma counted_pre_hash {F}(s:state 64 F) si pl fr:counted_layout s si pl fr ->pre_hash_count s si.
Proof. intros(hp & fp & sp & st & pad & H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F) si pl fr:memory_globals t=memory_globals s ->counted_layout s si pl fr ->counted_layout t si pl fr.
Proof.
intros Same (hp & fp & sp & st & pad & H).
pose proof(f_equal fst Same) as Mem;pose proof(f_equal snd Same) as Gr;change(memory t=memory s) in Mem;change(globals t=globals s) in Gr.
exists hp,fp,sp,st,pad;unfold arena_pointers,keccak_scratch_layout,payload_count_at in *;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition counted_at {F}(s:state 64 F) si:=exists pl fr,counted_layout s si pl fr /\Q si pl.


Theorem versioned_counted_layout {F}(s t:state 64 F) si pl fr ret:mapped s ->counted_layout s si pl fr ->
evaluate(function_body guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M (hp & fp & sp & st & pad & P & O & Sc & Lo & Sr & Obj & PlLo & Pr & k & Bound & Count) Run.
assert(Init:prior_heap s s hp fp sp) by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(versioned_prefix s s t hp fp sp _ Init Run Logic.I) as(_ & fin & Pf & Ofn & G & Cells).
assert(Keys:forall key,List.In key [strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)
by(intros key K;exact(full_globals_sound key _ (@QaW.preserves_key_sound F key 14) _ (versioned_keccak_slots key K) s t _ (proj1 M) Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold keccak_scratch_layout;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.


End Explicit.
End QaFo.

Module QcOv.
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
Import QcL QeL QaV QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QdX QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge.
Import QjX QbpD QaXr.
Import QaPJ QeG Qaz.
Import QcB Qcc QaM Qce QaWd Qac Qjh QdV QaSt Qmd Qci QaVo Qa0b QbvL QcJ QbvP.
Import QaEg Qbr Qej Qcj7 Qfr Qcf Qa31 QaFo.
Example allocation_after_state_init:
forallb(cut_entry tail_marker header_buffer_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker header_buffer_mark safe_before_init QG.entry_call=true /\
before_cut tail_marker header_buffer_mark safe_before_init block_hash_allocation=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(excluded_entry header_buffer_mark outside_system)(functions guestAst)=true /\
excludes_site header_buffer_mark outside_system payload_header_body=true /\header_buffer_mark block_hash_allocation=true /\
header_buffer_mark constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition below_attempt f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition allocation_continuation:=match block_hash_allocation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(excluded_entry header_buffer_mark below_attempt)(functions guestAst)=true /\
excludes_site header_buffer_mark below_attempt allocation_continuation=true /\below_attempt(strlit "alloc")=true /\
block_hash_allocation=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]allocation_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma allocation_marked:header_buffer_mark block_hash_allocation=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
 
Lemma allocation_reached_once {F}(s u:state 64 F):code s=guest_table ->reached block_hash_allocation s block_hash_allocation u ->u=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(a & t & Edge & Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table & Cont & Alloc & Shape).
pose proof allocation_marked as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(excluded_reach _ _ Table _ _ _ _ (child_code _ _ _ _ C Edge) No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(excluded_reach _ _ Table _ _ _ _ (child_code _ _ _ _ C Edge) Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma allocation_scan_sequence {F} p q (s u:state 64 F):
header_buffer_mark(Seq p q)=false ->excludes_site header_buffer_mark(fun _=>false)p=true ->
code s=guest_table ->reached(Seq p q)s block_hash_allocation u ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t block_hash_allocation u.
Proof.
intros Off Ex C Visit;destruct(reach_first _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof allocation_marked as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(excluded_reach header_buffer_mark(fun _=>false) ltac:(vm_compute;reflexivity) _ _ _ _ C Ex Sub) as No;pose proof allocation_marked;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma allocation_scan_binding {F} k e p (s u:state 64 F):
header_buffer_mark(Dec k One e p)=false ->reached(Dec k One e p)s block_hash_allocation u ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)block_hash_allocation u.
Proof.
intros Off Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ pose proof allocation_marked as Bad;rewrite <-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem allocation_scan_layout {F}(s sys:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached initialized_attempt_tail s block_hash_allocation sys ->
exists h,reached initialized_attempt_tail s header_binding h /\reached header_binding h block_hash_allocation sys /\positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(allocation_scan_binding k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(allocation_scan_sequence a b st sys eq_refl eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold checked_header_scan;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocation_header_inputs input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_hash_allocation sys ->
exists h hdr si pl key bs arr n,digit_workspace_before start si /\reached QG.entry_call start header_binding h /\
reached header_binding h block_hash_allocation sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(allocation_scan_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold heap_ptr_at in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
 
Theorem allocation_count_layout input ctxt s0 k s si lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_hash_allocation s ->has_word s(strlit "si")si ->
lower<=clock s ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists pl (hdr:word 64),counted_layout s si pl sponge_frontier /\digit_workspace_before start si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(allocation_header_inputs input ctxt s0 k s D At)
as(h & hdr & si0 & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof allocation_marked as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h block_hash_allocation s)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)].
{ exfalso;pose proof(f_equal header_buffer_mark Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 allocation_excluded) payload_header_body (set_locals ls(dec_clock h)) block_hash_allocation s (proj1 Mh) (proj1(proj2 allocation_excluded)) Tail)as No;congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(AtE:reached QG.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:descriptor_order start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(returning_header_pair input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) ltac:(lia) Top OrdA Prior Saved Run ltac:(lia))). }
 
change(reached(Seq panLang.Skip block_hash_allocation)out block_hash_allocation s)in Tail.
destruct(allocation_scan_sequence panLang.Skip block_hash_allocation out s eq_refl eq_refl (proj1(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Site Edge))) Tail)as(t & Skip & _ & Self).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(allocation_reached_once out s (proj1(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Site Edge))) Self)as ->.
assert(SiEq:si=si0)by(unfold has_word in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold has_word in Si;rewrite Si in SiS;injection SiS as <-;reflexivity).
subst si.
destruct(header_buffer_arenas start out lower M (declaration_base _ _ _ D) Prior Saved At Cut)as(hp & fp & sp & P & O).
assert(Floor:allocated_through(w2n hdr)(globals out))by(exact(returning_payload_header_floor entry fin (w2n hdr) ret (proj1 Mh) ltac:(exists hdr;split;[exact H|lia]) Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z & Z & Lo & _);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as <-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite frame_slot_offset;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,sponge_state_address,sponge_pad_address;split;[exact P|split;[exact O|split;[exact(header_buffer_scratch_layout start out M (declaration_base _ _ _ D) At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End QcOv.

Module QddX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qa0 Qbm QdV QaO QbA Qws QdQ QkJ.
Open Scope N_scope.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae.
Import QbG Qdb Qci.
Import QaA QfL QaHT QaAb Qb6 QdC Qbu.
Import QfK QaOW QaHm Qara.
Import QaZ Qcp QaL Qeo Qag Qce Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q00 QaN8 QbT QaNk QgQ QbP Qab QbW.
Import extra.
Import Qax3 QEQ QdG.
Import Qbx Qj6 QaM Qaj Qc2.
Import QbCX QbLB Qes Qao Qat Qad QayW QaO.
Import QdL QeX Qaf Qac Qjj QbQn.
Import Q2L.
Import Qb2u Qfr.
Import ProtectedGlobal QaW.
Import Qaa Qb2v Qcj3 QCK.
Import QaFo Qgj QcW QbvO QbvQ.
 
Theorem counted_header_from_invariant {F} root(start s t:state 64 F) si pl fr ret (I:state 64 F ->Prop):
mapped start ->reached root start header_body s ->I(state_frame s) ->
(forall u,I(state_frame u) ->counted_layout u si pl fr) ->
returning_frame_calls root start I division_writer ->
evaluate(header_body,s)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ Site Run) as(u & last & Path & Reach & _ & End).
pose proof(fee_prefix_frame root start I (proj1 M) Writers _ _ _ _ Path Site Check Count) as Inv.
destruct(Layout u Inv) as(hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell).
destruct(marked_validation_frame u last hp fp sp st pad fr ret (path_mapped _ _ _ _ M Reach) P O Sc End) as(Ptr & Scratch & W).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(z & Body & Mg);rewrite Run in Body;injection Body as <-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem header_words_keep_count {F}(start en t:state 64 F) ws si pl fr ret:
mapped start ->reached QG.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->
counted_layout en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->
evaluate(header_body,en)=(Some(panSem.Return ret),t) ->counted_layout t si pl fr.
Proof.
intros M Root Ws (hp & fp & sp & st & pad & P & O & Sc & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) Above AbovePl Run.
pose proof(validator_division_frame start en ws M Root Ws) as Words.
assert(Men:mapped en) by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u st pad fr /\memory u si=panSem.Word pl /\ memory u (pl+n2w 40)%w=panSem.Word(n2w k)).
apply(counted_header_from_invariant header_body en en t si pl fr ret I Men (reached_root _ _) ltac:(unfold I;auto 6));[| |exact Run].
- intros u (Ptr & Scratch & A & B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E (Ptr & Scratch & A & B).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(QaW.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 Men) _ _ Reach) E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above) as W.
pose proof(Words f vs pc ls sh H L u v val Reach E (pl+n2w 40)%w AbovePl) as V.
unfold I,arena_pointers,keccak_scratch_layout;change(globals(state_frame v)) with(globals v);change(memory(state_frame v)) with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import Qak Qap QJ QcOv QjX QcJ QhR Qav QeP Qdg Qai Qah.
Definition above_digit_workspace {F}(start:state 64 F)(si pl:word 64):=forall ws,heap_ptr_at(startup_mpt_state start)ws ->
w2n ws+640<=w2n si /\w2n ws+640<=w2n(pl+n2w 40)%w.


 




 
End QddX.

Module QaXu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qa0 Qbm QdV QaO QbA Qws QdQ QkJ.
Open Scope N_scope.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae.
Import QbG Qdb Qci.
Import QaA QfL QaHT QaAb Qb6 QdC Qbu.
Import QfK QaOW QaHm Qara.
Import QaZ Qcp QaL Qeo Qag Qce Qa0 Qa5 QU.
Import Qcy QaW Qa1 Q00 QaN8 QbT QaNk QgQ QbP Qab QbW.
Import extra.
Import Qax3 QEQ QdG.
Import Qbx Qj6 QaM Qaj Qc2.
Import QbCX QbLB Qes Qao Qat Qad QayW QaO.
Import QdL QeX Qaf Qac Qjj QbQn.
Import Q2L.
Import Qb2u Qfr.
Import ProtectedGlobal QaW.
Import Qaa Qb2v Qcj3 QCK.
Import Qan Qax Qbsl Qcl.
Import QaFo QddX QcOv QbvQ QcW QhR Qak Qav Qap QJ Qah Qai QbY.
Lemma route_clock {F} ds p (s:state 64 F) q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b & u & _ & Edge & Tail);pose proof(child_clock_bound _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
 
Definition timed_payload_count {F}(start:state 64 F) lower:=forall s si,
reached QG.entry_call start environment_setup s ->lower<=clock s ->has_word s(strlit "si")si ->
exists hp fp sp pl,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n si+8<=w2n hp /\
memory s si=panSem.Word pl /\w2n(pl+n2w 40)%w+8<=w2n hp /\payload_count_at(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem timed_counted_at_versioned_binding {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start block_hash_allocation s ->lower<=clock s ->has_word s(strlit "si")si ->counted_at Q s si) ->
forall t si,reached QG.entry_call start vvh_site t ->lower<=clock t ->has_word t(strlit "si")si ->counted_at Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U & Slot & Check & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site) as(s & At & Path);pose proof(path_mapped _ _ _ _ M At) as Ms.
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (proj1 Ms) Path) as Vars;pose proof(route_clock _ _ _ _ _ Path) as Later.
destruct(Counts s si At ltac:(lia) ltac:(unfold has_word in *;rewrite <-Vars;exact Si)) as(pl & front & (hp & fp & sp & st & pad & P & O & Scratch & Lo & Hi & Obj & PlLo & PlHi & k & Cap & Cell) & Qp).
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b st pad front).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(QaW.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(QaW.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold arena_pointers,keccak_scratch_layout;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a) by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem timed_counted_payload_count {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start block_hash_allocation s ->lower<=clock s ->has_word s(strlit "si")si ->counted_at Q s si) ->
(forall si pl fr s en out ret,reached QG.entry_call start validation_site s ->has_word s(strlit "si")si ->
reached validation_call s header_body en ->counted_layout en si pl fr ->Q si pl ->
evaluate(header_body,en)=(Some(panSem.Return ret),out) ->counted_layout out si pl fr) ->
timed_payload_count start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ start t Entry (proj1 M) At) as(s & Vs & q & z & [= <-] & Edge & _ & ->).
assert(Check:evaluate(validation_call,s)=(None,t)) by(inversion Edge;subst;assumption);pose proof(child_clock_bound _ _ _ _ Edge) as Late1.
assert(Sis:has_word s(strlit "si")si) by(unfold has_word in *;rewrite(proj1(discard_done _ _ _ _ Check)) in Si;exact Si).
destruct(recover_route _ _ _ _ start s U (proj1 M) Vs) as(b & V & Steps).
pose proof(path_mapped _ _ _ _ M V) as Mb.
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (proj1 Mb) Steps) as Vars;pose proof(route_clock _ _ _ _ _ Steps) as Late2.
destruct(timed_counted_at_versioned_binding start M Counts b si V ltac:(lia) ltac:(unfold has_word in *;rewrite <-Vars;exact Sis)) as(pl & fr & Pre & Qp).
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(versioned_counted_layout Q en mid si pl fr rv Mb Pre Run) as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
assert(PreS:counted_layout s si pl fr) by(exact(counted_same mid s si pl fr Same Post)).
destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(args & pc2 & ps & sh & ret & out & Args2 & L & Eval & _ & ->).
assert(Clock:clock s<>0) by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn validation_call) in Bad;cbn [evaluate_body validation_call] in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One))) by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs) as Ms.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn2 L) as ->.
assert(HeaderEntry:reached validation_call s header_body (set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with (rt:=sh);exists args;repeat split;eassumption]. }
apply layout_implies_input_count;apply(counted_pre_hash _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.

Theorem timed_count_source {F}(start pub:state 64 F) n:mapped start ->
reached QG.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")n ->
exists en si pl,reached QG.entry_call start block_body en /\clock pub<=clock en /\has_word en(strlit "si")si /\
memory en si=panSem.Word pl /\gas_cell en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(recover_route _ _ _ _ _ _ block_array_path (proj1 M) Site) as(st & At & Tail).
pose proof(route_clock _ _ _ _ _ Tail) as T0;destruct Tail as(q & after & [= <-] & Edge & Steps).
assert(Alloc:evaluate(allocate_output,st)=(None,after)) by(inversion Edge;subst;assumption).
pose proof(lexical_slot [seq_second;binding_tail;seq_second] at_receipt_array (Seq clear_output output_tail) receipt_alloc (strlit "ntx") after pub (proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At))) Steps) as Slots.
rewrite(global_call_locals _ _ _ _ _ Alloc) in Slots.
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) At) as(en & Re & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
pose proof(child_clock_bound _ _ _ _ E1) as T1;pose proof(child_clock_bound _ _ _ _ E2) as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(pl & ->);destruct(local_field_pointer en(strlit "si")0 pl V) as(si & Si & Object) end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(count & ->);destruct(local_field_pointer _ (strlit "pl")40 count V) as(pl2 & Pl & C) end.
unfold has_word in Pl;cbn [locals set_var set_locals] in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
unfold has_word in N;rewrite Slots in N;cbn [locals set_var set_locals] in N;rewrite FLOOKUP_UPDATE in N;injection N as <-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold gas_cell in Object;rewrite(proj1 WORD_ADD_0) in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start block_body en ->
exists u,reached QG.entry_call start exec_call u /\clock en<=clock u /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents QG.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
pose proof(child_clock_bound _ _ _ _ Edge) as T;apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls QG.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem timed_validation_count {F}(start pub:state 64 F) n:mapped start ->
reached QG.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")n ->
exists s si,reached QG.entry_call start environment_setup s /\clock pub<=clock s /\has_word s(strlit "si")si /\
forall hp fp sp previous,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->gas_cell s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(timed_count_source start pub n M Site N) as(en & si & pl & At & T0 & Si & Obj & Count).
destruct(timed_execute_caller start en M At) as(c & Call & T1 & _ & Mc & _ & SiC).
destruct execute_from_setup as(Q & U & Ch & Slot).
destruct(recover_route _ _ _ _ start c Q (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c) by(inversion Edge;subst;reflexivity);subst z.
destruct(recover_route _ _ _ _ start c U (proj1 M) Z) as(s & Src & Steps).
pose proof(route_clock _ _ _ _ _ Steps) as T2;pose proof(path_mapped _ _ _ _ M Src) as Ms.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Steps)) as(last & Run & Mg).
change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix c) in Steps.
destruct Steps as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i)) by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j)) by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix) by(exact(proj2(proj2 U))).
pose proof(lexical_slot _ _ _ _ _ _ _ U' Slot (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest) as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold has_word in *;rewrite SiC,Slots,(global_call_locals _ _ _ _ _ Alloc) in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(before_execute_words s last hp fp sp Ms P O Run) as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a) by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as <-;unfold gas_cell in *;rewrite <-(Rel _ Lp);exact Count.
Qed.

Lemma timed_receipt_count_size {F}(start:state 64 F) lower:
mapped start ->timed_payload_count start lower ->forall u n,
reached QG.entry_call start receipt_alloc u ->lower<=clock u ->has_word u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(timed_validation_count start u n M Site N) as(s & si & At & Late & Si & Transfer).
destruct(Count s si At ltac:(lia) Si) as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & k & Cap & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit) as Stored;unfold gas_cell in Stored;rewrite Word in Stored;injection Stored as <-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;change(k<=4294967296) in Cap;lia).
change(dimword 64) with 18446744073709551616;change(k<=4294967296) in Cap;lia.
Qed.
Example validation_call_keeps_workspace':
keeps_key workspace_key post_workspace_function validation_call=true /\before_call "validate_header" validation_site=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem initialized_timed_payload_count input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
timed_payload_count start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(timed_counted_payload_count(above_digit_workspace start)lower start M).
- intros s si At Cut Si.
destruct(allocation_count_layout input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl & hdr & Layout & Digit & Gap & PlHi).
exists pl,sponge_frontier;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps & Mark).
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) Mark Vs)as(ws & Hw & Ws).
assert(Root:reached QG.entry_call start header_body en)by(eapply reached_trans;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked validation_call s header_body en (proj1(path_mapped _ _ _ _ M Vs)) Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove & PlAbove).
exact(header_words_keep_count start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
 
Theorem initialized_timed_receipt_count_size input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall u n,reached QG.entry_call start receipt_alloc u ->lower<=clock u ->has_word u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(timed_receipt_count_size start lower M (initialized_timed_payload_count input ctxt s0 k lower D Prior Saved)).
Qed.
End QaXu.

Module Qa5p.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qgg QaM.
Open Scope N_scope.

Import Classical.
Import string.
Import QaL QaM.
Definition bound_shape {F}(s:state 64 F) key sh:=
exists v,FLOOKUP(locals s)key=Some v /\ shape_of v=sh.
Definition shape_after_bind key (accept:shape->bool) name actual known:=
if bool_decide(key=name:>mlstring) then accept actual else known.
Fixpoint shape_spine (mark:prog 64->bool) key (accept:shape->bool) known p:bool:=
if mark p then known else match p with
|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept (shape_after_bind key accept k actual known)b
|Seq a b=>shape_spine mark key accept (known && framed key a)b
|_=>false end.
Lemma bound_shape_after {F} key sh accept k actual known (s t:state 64 F) v:
(forall sh',accept sh'=true -> sh'=sh) -> shape_of v=actual -> (known=true ->bound_shape s key sh) ->
shape_after_bind key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold shape_after_bind;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w & W & S);exists w;split;[|exact S].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem shape_spine_sound {F} mark target (u:state 64 F) p s key sh accept :
(forall sh',accept sh'=true ->sh'=sh) ->
caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true ->
(known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn [shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply bound_shape_after;auto.
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K & Frame);destruct(Live K)as(v & V & S).
exists v;split;[rewrite(framed_sound _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply bound_shape_after;auto.
Qed.
End Qa5p.

Module QJO.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import QNL QKH QfZ Qbr QaV Qbc QbQ Qbq QaO.
Definition stable_element_mark(p:prog 64):=match p with
|Store(Op asm.Add [Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=outside_block_callers f &&negb(bool_decide(f=strlit "process_transaction")).
Definition zero_log_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition read_signature(p:prog 64):=match p with
|Dec k sh e (Seq a (Seq b c))=>Some(k,sh,e,a,b,excludes_site stable_element_mark outside_transaction c)
|_=>None end.
Definition stable_signature:=Some(strlit "stable_lp",One,stable_ptr_read,zero_log_index,stable_copy_loop,true).
Example stable_element_paths:
forallb(cut_entry stable_read_mark stable_element_mark (fun _=>true))(functions guestAst)=true /\
before_cut stable_read_mark stable_element_mark (fun _=>true) receipt_prefix=true /\
before_cut stable_read_mark stable_element_mark (fun _=>true) stable_element_store=false /\
map read_signature(guest_sites stable_read_mark receipt_prefix)=[stable_signature;stable_signature] /\
forallb(excluded_entry stable_element_mark outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma stable_read_spine p:read_signature p=stable_signature ->
exists rest,p=Dec(strlit "stable_lp")One stable_ptr_read (Seq zero_log_index(Seq stable_copy_loop rest)) /\
excludes_site stable_element_mark outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold stable_signature;intros E;injection E as -> -> -> -> -> Ex;eauto.
Qed.

Local Opaque receipt_prefix guestAst guest_table.
End QJO.

Module QaCq.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import Qa5p QJO Qbp.
Inductive receipt_payload:= receipt_first |receipt_second | receipt_log_pointer.
Definition payload_name k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition payload_shape k:=match k with receipt_log_pointer=>One|_=>Comb[One;One] end.
Definition payload_mark k (p:prog 64):=match k,p with
|receipt_first,Store _ (RField 0 (Var Local n))=>bool_decide(n=strlit "rc")
|receipt_second,Store _ (RField 1 (Var Local n))=>bool_decide(n=strlit "rc")
|receipt_log_pointer,Store (Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs")
|_,_=>false end.
Definition payload_parent k (p:prog 64):=match p with Seq a b=>payload_mark k a &&negb(payload_mark k b)|_=>false end.
Definition payload_accept k s:=match k,s with
|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma accepted_payload_shape k sh:payload_accept k sh=true ->sh=payload_shape k.
Proof. destruct k,sh;cbn [payload_accept payload_shape];try discriminate;try reflexivity;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,
receipt_origins(payload_mark k)(payload_parent k) /\
forallb(excluded_entry(payload_parent k) outside_transaction_entry)(functions guestAst)=true /\
checked_spine(payload_parent k)outside_transaction_entry receipt_prefix=true /\
shape_spine(payload_parent k)(payload_name k)(payload_accept k)false receipt_prefix=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.

Theorem typed_receipt_store {F}(s u:state 64 F) k a e v:
code s=guest_table ->reached receipt_prefix s (Store a e) u ->payload_mark k (Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin & Closed & Check & Shape).
destruct(receipt_parent _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ (accepted_payload_shape k) Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn [payload_mark]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
all:cbn [payload_name]in Var;cbn [payload_shape]in Sh.
1,2:destruct(shaped_pair raw Sh)as(w & z & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
destruct(shaped_one raw Sh)as(w & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End QaCq.

Module Qv9.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Definition receipt_field_address high:exp 64:=Op asm.Add
([gas_load(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++
(if high:bool then [Const(n2w 8)]else [])).
Definition remaining_receipt_stores :list(exp 64*exp 64):=
[(receipt_field_address false,RField 0 (Var Local(strlit "rc")));
(receipt_field_address true,RField 1 (Var Local(strlit "rc")));
(Var Local(strlit "slot"),panLang.Load One(log_index_address(strlit "lp")));
(Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition direct_receipt_store p:=receipt_store p && negb(receipt_block_store p || stable_write_mark p || stable_element_mark p).
Example remaining_stores_checked:
filter direct_receipt_store (invariant_sites receipt_leaf receipt_prefix) =
map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores /\
filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)=[stable_element_store].
Proof. vm_compute;split;reflexivity. Qed.

Theorem remaining_receipt_store_shape {F}(s u:state 64 F) a e v:
code s=guest_table ->reached receipt_prefix s (Store a e) u ->List.In(a,e)remaining_receipt_stores ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At [E|[E|[E|[E|[]]]]] V;injection E as <- <-.
- exact(typed_receipt_store s u receipt_first _ _ v C At eq_refl V).
- exact(typed_receipt_store s u receipt_second _ _ v C At eq_refl V).
- exact(scalar_load_word u _ v V).
- exact(typed_receipt_store s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End Qv9.

Module Qb2L.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QRr Qjj.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QaON QH2 QgW.
Import QbPI Qad Qa4 Qat.
Lemma heap_alloc_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_alloc).
Proof.
apply(avoids_exception_sound _ (fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply trap_excludes_evm|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma list_push_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_lst_push).
Proof.
apply(avoids_exception_sound _ (fun f=>(bool_decide(f=strlit "alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply heap_alloc_excludes_evm|discriminate L].
+ rewrite(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(memcpy_never_throws s t _ err).
- vm_compute;reflexivity.
Qed.

Lemma receipt_push_returns {F}(s t:state 64 F) r:
code s=guest_table -> evaluate(function_body guestFn_lst_push,s)=(r,t) ->finish_or_error r ->
exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn [finish_or_error]in Flow;subst tag;exfalso;exact(list_push_excludes_evm s t err C E).
Qed.
End Qb2L.

Module QJG.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import QaV Qb2L Qv9 Qof Qa4.
Definition list_slot_name (stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition list_slot_offset (stable:bool):N:=if stable then 72 else 40.
Definition receipt_list_args stable: list(exp 64):=[gas_load(strlit "bo")(list_slot_offset stable);Const(n2w 8)].
Definition push_store_payload stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs") else panLang.Load One(log_index_address(strlit "lp")).
Definition pushed_store stable:=Store(Var Local(list_slot_name stable))(push_store_payload stable).
Definition pushed_store_mark stable (p:prog 64):=if stable:bool then payload_mark receipt_log_pointer p else
match p with Store(Var Local k)(panLang.Load One(Op asm.Add [Var Local name;_]))=>
bool_decide(k=strlit "slot") && bool_decide(name=strlit "lp")|_=>false end.
Definition pushed_store_parent stable (p:prog 64):=match p with Seq a b=>pushed_store_mark stable a &&negb(pushed_store_mark stable b)|_=>false end.
Definition push_parent_mark (p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition bound_call_signature (p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition receipt_push_signature stable:=Some(list_slot_name stable,One,strlit "lst_push",receipt_list_args stable).
Definition push_command (p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings :
map bound_call_signature(filter push_command(invariant_sites receipt_leaf receipt_prefix))=
[receipt_push_signature false;receipt_push_signature true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,
receipt_origins(pushed_store_mark stable)(pushed_store_parent stable) /\
receipt_origins(pushed_store_parent stable)push_parent_mark /\
map bound_call_signature(guest_sites(immediate_mark(pushed_store_parent stable))receipt_prefix)=
[receipt_push_signature stable;receipt_push_signature stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition receipt_vector_slots {F}(s:state 64 F) frame:=forall stable tail u l,
reached receipt_prefix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->returning_log_slot u l (cells frame).

Lemma receipt_push_entry {F}stable (u:state 64 F)b ls rt:
code u=guest_table ->QJ.entry_call u (strlit "lst_push")(receipt_list_args stable)b ls rt ->
exists l,eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) /\ b=function_body guestFn_lst_push /\
set_locals ls(dec_clock u)=log_push_entry u l.
Proof.
intros C(vs & A & L & _);cbn [receipt_list_args extra.OPT_MMAP]in A.
destruct(eval u (gas_load(strlit "bo")(list_slot_offset stable)))as[val|]eqn:E;[|discriminate A].
destruct(scalar_load_word u _ _ E)as[l ->];injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exists l;repeat split.
Qed.

Lemma push_signature_site stable p:bound_call_signature p=receipt_push_signature stable ->
exists tail,p=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.

Theorem receipt_push_invocation {F}(s:state 64 F) frame p args:
code s=guest_table -> receipt_vector_slots s frame ->List.In p(invariant_sites receipt_leaf receipt_prefix) ->
calls_here p (strlit "lst_push") args ->
preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p (strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:push_command p=true)by(destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Member:List.In p(filter push_command(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
pose proof(in_map bound_call_signature _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply push_signature_site;symmetry;exact E. }
destruct Site as(stable & tail & ->);destruct Here as(_ & <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct(receipt_push_entry stable u b ls rt Cu Enter)as(l & Operand & -> & State).
destruct(receipt_push_returns (set_locals ls(dec_clock u)) z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.

Theorem pushed_destination_separate {F}stable (s u:state 64 F) frame dst:
code s=guest_table ->receipt_vector_slots s frame ->reached receipt_prefix s (pushed_store stable)u ->
eval u (Var Local(list_slot_name stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First & Second & Shapes).
assert(Mark:pushed_store_mark stable(pushed_store stable)=true)by(destruct stable;reflexivity).
destruct(receipt_parent _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [pushed_store_parent]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:pushed_store_parent stable(Seq(pushed_store stable) q2)=true)by(cbn [pushed_store_parent];rewrite Mark,R;reflexivity).
destruct(receipt_parent _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [push_parent_mark]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup) as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(reached_selected (immediate_mark(pushed_store_parent stable)) _ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map bound_call_signature _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:bound_call_signature cmd=receipt_push_signature stable)by(destruct Sig as[<-|[<-|[]]];reflexivity) end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct(receipt_push_entry stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(function_body guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn [eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End QJG.

Module Q4J.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbo Qah Qax QaON QRr.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition exception_leaf (p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false
|panLang.Break|panLang.Continue|Primitive _ _ _=>false
|_=>negb(avoids_exception tag (fun _=>false) p) end.
Hypothesis table_closed:forallb(excluded_entry exception_leaf allowed)(functions guestAst)=true.
Local Lemma leaf_contracts {F} (f:funname)(vs:list(panSem.v 64)) b ls rt:
(fun _:funname=>false) f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag tag F b.
Proof. discriminate 1. Qed.
Lemma closed_exception_free {F}(x:prog 64*state 64 F):
code(snd x)=guest_table ->excludes_site exception_leaf allowed(fst x)=true ->
forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(child_decreases _ _ _ _ Step)).
- exact(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root p st) Step)).
- exact(exclusion_step _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag (fun _=>false) p=true ->False).
{ intros Safe;exact(@avoids_exception_sound tag (fun _=>false) (@leaf_contracts) F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn [excludes_site exception_leaf] in Q;
rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _) as [vs|] in E;[destruct(pan_primop _ _) in E;[destruct(is_valid_value _ _ _ _) in E|]|];discriminate E].
- destruct(eval st e) as [v|] eqn:V;[|discriminate E];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ B).
- destruct(evaluate(p1,st)) as [[res|] u] eqn:L.
+ injection E as -> <-;exact(Desc _ _ (seq_left_run _ _ _) _ L).
+ exact(Desc _ _ (seq_right_run _ _ _ _ L) _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by(intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ R)].
all:exact(Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto)) _ E).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res as [| | | |val|label exn|event]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct o as [[[[k name]|] h]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
+ pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) u) as D.
destruct o as [[dst [[caught [binding body]]|]]|];try solve[injection E as -> -> _;exact(D B)].
destruct(bool_decide(label=caught)) eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> -> _;exact(D B)].
destruct(FLOOKUP(eshapes st)label) as [shape|] eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ E).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
exact(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T) _ Tail).
+ injection E as -> -> _;exact(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Ent) _ B).
Qed.
End Closed.
End Q4J.

Module QK4.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Definition receipt_field_source high:= RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End QK4.

Module Qba3.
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
Import QaA QT QU Qba QcS Qfo QQ Qat QN Qhl Qad Qae.
Import Qa9.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation cpbody:=(function_body guestFn_acct_copy).
Lemma acct_copy_range {F}(s t:state 64 F)hp rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=heap_next hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n heap_limit /\globals t=globals s |+(strlit "heap_ptr",ValWord next) /\ unchanged_around_bytes s t (w2n hp) 56.
Proof.
intros M H Hi Run next;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z(n2w 56) val(proj1 M)eq_refl Alloc)as(base & Ptr & Grow & Top & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in *.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(returning_sequence copy (panLang.Return(Var Local(strlit "b"))) b last rv eq_refl Tail)as(u & Write & Ret).
assert(Cb:code b=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:has_word b(strlit "b")hp)by(unfold b;apply bind_same).
destruct(Qfo.copy_call_range b u (Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56)) hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity) ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia) Write)as(Lu & Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ copy_globals_env copy eq_refl b u _ Cb Write)).
assert(Ku:has_word u(strlit "b")hp)by(unfold has_word;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold has_word in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as <- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s |+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End Qba3.

Module QasR.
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
Import QaA QT QU Qba QcS Qfo QQ Qat QN Qhl Qad Qae.
Import Qa9.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qba3.
Definition fresh_allocation_frame {F}(s t:state 64 F)(floor next:word 64):=
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(function_body guestFn_acct_copy).
Lemma acct_copy_fresh {F}(s t:state 64 F)hp rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=heap_next hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n heap_limit /\fresh_allocation_frame s t hp next.
Proof.
intros M H Hi Run next;destruct(acct_copy_range s t hp rv M H Hi Run)as(R & B & G & Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End QasR.

Module QaBr.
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
Import QasR Qbl QaA QT Q06 QU QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma fresh_account_copy_call {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(account_copy_call,s)=(None,t) ->
has_word t(strlit "a")hp /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\fresh_allocation_frame s t hp(heap_next hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc & ls & rt & rv & z & (vs & A & L & NZ) & Body & Frame & Bind).
assert(Fn:FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(acct_copy_fresh en z hp rv M H Hi Body)as(-> & Bound & G & W)end.
split;[unfold has_word;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(state_frame t)=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma account_update_before_commit {F} root (start b fin:state 64 F) hp rv:
mapped start ->reached root start after_account_lookup b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) /\state_frame fin=state_frame post /\clock fin=clock post /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
memaddrs mid=memaddrs b /\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached root start after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached root start commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End QaBr.

Module QaMw.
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
Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Definition returning_account_leaf {F} root (start:state 64 F) body (P Q:state 64 F->Prop):=
forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition funded_heap_assertion {F}(frame:heap_assertion)(s:state 64 F):=
holds frame(memory s) /\exists hp,heap_ptr_at s hp /\owned_below frame hp /\w2n hp<=w2n heap_limit.
Lemma commit_balance_returns_frame {F} root (start mid post:state 64 F) frame rv:
mapped start ->returning_account_leaf root start commit_body (funded_heap_assertion frame) (fun s=>holds frame(memory s)) ->
reached root start commit_balance mid ->funded_heap_assertion frame mid ->
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At) Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
change(holds frame(memory(state_frame u)));rewrite Frame;exact Kept.
Qed.
Theorem credit_preserves_older_frame {F} root (start:state 64 F) frame:
mapped start ->
returning_account_leaf root start lookup_body (fun s=>holds frame(memory s)) (funded_heap_assertion frame) ->
returning_account_leaf root start commit_body (funded_heap_assertion frame) (fun s=>holds frame(memory s)) ->
returning_account_leaf root start credit_body (fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(account_update_before_commit _ start b fin hp rv M Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & _).
assert(Ready:funded_heap_assertion frame mid).
{ split;[exact(frame_below frame hp (memory b)(memory mid) W Owned Live)|].
exists(heap_next hp(n2w 56));split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(commit_balance_returns_frame _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(state_frame t)));rewrite End;change(holds frame(memory(state_frame fin)));rewrite Finish;exact Kept.
Qed.
End QaMw.

Module Qbgj.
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
Import QaA QT Q06 QU QaBr QaMw QZ QaI QaG QQ Qab Qaf QJ Qac Qey Qbx QN QcD Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).
Definition clear_after_destroy:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition clear_after_lookup:=match clear_after_destroy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition clear_first_store:=match clear_after_lookup with Seq _ q=>q|_=>Skip end.
Definition clear_last_store:=match clear_first_store with Seq _ q=>q|_=>Skip end.

Lemma copied_field_frame {F}(s t:state 64 F)hp off value frame:
mapped s ->has_word s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->
holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
holds frame(memory t) /\globals t=globals s /\has_word t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
split;[|split;[exact G|unfold has_word;rewrite L;exact A]].
apply(holds_local frame (memory s)(memory t));[|exact Live].
intros x Cell;refine(store_above s t _ _ _ (w2n hp) M (increment_eval _ _ _ _ A) _ E x _).
- rewrite frame_slot_offset by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem clear_preserves_older_frame {F} root (start:state 64 F) frame:
mapped start ->
returning_account_leaf root start (function_body guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->
returning_account_leaf root start (function_body guestFn_get_account) (fun s=>holds frame(memory s))(funded_heap_assertion frame) ->
returning_account_leaf root start (function_body guestFn_modify_state_commit)(funded_heap_assertion frame)(fun s=>holds frame(memory s)) ->
returning_account_leaf root start clear_body (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "destroy_storage")args) clear_after_destroy s t rv eq_refl Run)as(u & Invoke & Tail).
destruct(returning_local_call s u None(strlit "destroy_storage")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(state_frame u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start clear_after_destroy u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & _).
assert(Fn2:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ AtU) Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence account_copy_call clear_first_store b fin rv eq_refl Rest)as(c & Copy & Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b c hp Mb H Hi Copy)as(Ac & Range & (G & W)).
assert(Lc:holds frame(memory c))by(exact(frame_below frame hp (memory b)(memory c) W Owned Lz)).
assert(AtC:reached root start clear_first_store c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 0))(Const(n2w 0))) clear_last_store c fin rv eq_refl Writes)as(d & Zero & More).
pose proof(w2n_lt(heap_next hp(n2w 56)))as Limit.
destruct(copied_field_frame c d hp 0 _ frame (path_mapped _ _ _ _ M AtC) Ac ltac:(lia) Owned Lc Zero)as(Ld & Gd & Ad).
assert(AtD:reached root start clear_last_store d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash"))) commit_balance d fin rv eq_refl More)as(mid & Hash & After).
destruct(copied_field_frame d mid hp 48 _ frame (path_mapped _ _ _ _ M AtD) Ad ltac:(lia) Owned Ld Hash)as(Lm & Gm & _).
assert(At:reached root start commit_balance mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:funded_heap_assertion frame mid).
{ split;[exact Lm|];exists(heap_next hp(n2w 56));split;[unfold heap_ptr_at;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(state_frame t)));rewrite End;exact(commit_balance_returns_frame _ _ _ _ _ _ M Commit At Ready After).
Qed.
End Qbgj.

Module QH8.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Definition receipt_helper_names:=map strlit ["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition receipt_helper_family:=map strlit [
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition receipt_family_member (f:funname):=existsb(fun k=>bool_decide(f=k))receipt_helper_family.
Example checked_receipt_family:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))receipt_family_member)(functions guestAst)=true /\
forallb receipt_family_member receipt_helper_names=true.
Proof. vm_compute;split;reflexivity. Qed.
End QH8.

Module QjU.
Import Base Classical.
Import panLang.
Import panSem.
Import QJ Qan QaL Qbu QTA Qbc Qaa.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition call_origins (p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=
forall site u f args b ls rt,reached q t site u ->calls_here site f args ->
QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma enter_observed_call p(s:state 64 F)site u f args b ls rt:
reached p s site u ->calls_here site f args ->QJ.entry_call u f args b ls rt ->
reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma before_mark_call_origins mark p(s:state 64 F):call_origins p s (before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;
cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(reach_first _ _ _ _ At)as[(<- & <-)|(q & z & Edge & _)];[contradiction|inversion Edge]].
all:try solve[eapply enter_observed_call;[exact At|exact Here|exact Enter]].
all:destruct(reach_first _ _ _ _ At)as[(<- & <-)|(q & z & Edge & Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[calls_here]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all: first [
eapply reached_trans;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply reached_trans;[eapply reached_child;[constructor|apply seq_left_run]|eapply enter_observed_call;[exact Tail|exact Here|exact Enter]]
|eapply reached_trans;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply reached_trans;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply enter_observed_call;[exact Tail|exact Here|exact Enter]]
|eapply reached_trans;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End QjU.

Module QbvZ.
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
Import QbW QT QaMw Qho QdT QaG QQ Qab Qaf Qac QaP Qey QdL QN Qrn Qao.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation empty_body:=(function_body guestFn_acct_empty).
Local Abbreviation get_body:=(function_body guestFn_get_account).
Definition after_optional:=match get_body with DecCall _ _ _ _ q=>q|_=>Skip end.
End QbvZ.

Module QapX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbY Qax Qbi Qtg QrU Qot Qat Qad Qae QU Qcd QbJ Qbr QbB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qv2 Qch Qck QcK Qdz.
Lemma scoped_sole_parent {F} root mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
mark root=false ->collect_sites(immediate_mark mark)root=[] ->code wrapper=guest_table ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P root wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma scoped_fresh_destination {F} root (wrapper caller:state 64 F)(floor:N) call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qcd.writer_family)(functions guestAst)=true) ->
collect_sites(immediate_mark mark)root=[] ->collect_sites(immediate_mark seqmark)root=[] ->output_tail_floor_check root=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->pointer_property(above_floor floor)wrapper ->
reached root wrapper call caller ->
exists dst,has_word caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Import QiT QakP.
End QapX.

Module QyS.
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
Import QT QN QJ Qaf Qan Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ Qbi QU QaG Qf3 QaV Qbm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda QcK Qck Qcd.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Definition lookup_family_member f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(excluded_entry other_dispatch_hash lookup_family_member)(functions guestAst)=true /\
excludes_site other_dispatch_hash lookup_family_member query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition receipt_sponge {F}(s:state 64 F)(base:word 64):=w2n sponge_frontier<=w2n base /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->
keeps_key k after_keccak_init message_wrapper=true /\keeps_key k after_keccak_init receipt_prefix=true /\scratch_key_table k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem returned_receipt_sponge {F}(start wrapper ret:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start message_wrapper wrapper ->
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->receipt_sponge ret base.
Proof.
intros M B Enter Run;pose proof(path_code _ _ (proj1 M) _ _ Enter)as C.
destruct(message_buffer_allocated _ _ _ C Run)as(out & V & Hp & _);unfold ValWord in V;injection V as <-.
destruct(wrapper_sponge_region start wrapper base M B Enter Hp)as(Floor & Layout).
destruct(Layout _ _ (reached_root _ _))as(St & Pad & Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G & _ & T);exact(run_keeps_key _ _ T (message_wrapper,wrapper) C G _ _ Run). }
split;[exact Floor|unfold keccak_scratch_layout;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.


Lemma exact_account_hash p:hash_site p=true ->p=account_hash.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End QyS.

Module Qaj2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda Qbi QU Qa9 QaG Qf3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).




Example lookup_nibble_arguments:
forallb(excluded_entry invalid_key_copy receipt_family_member)(functions guestAst)=true /\
excludes_site invalid_key_copy receipt_family_member query=true /\keeps_key nibble_key after_mpt_calls receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qaj2.

Module QJ9.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaL Qbu QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.

Theorem before_mark_clock {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
Import QfH.
End QJ9.

Module QH4.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Definition list_growth:=match function_body guestFn_lst_push with
|Dec _ _ _ (Dec _ _ _ (Seq (If _ yes _) _))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q (s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.

Theorem growing_log_storage {F}(s t:state 64 F) l hp count:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "esz")(n2w 8) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u & Copy & Stores);destruct(split_normal _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w 8) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (8*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QH4.

Module QaHU.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Theorem full_log_slot_state {F}(s t:state 64 F) l hp count rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 8) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w 8:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_log_storage entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.

Theorem full_log_slot {F}(s t:state 64 F) l hp count rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 8) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(full_log_slot_state s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr & _ & _ & _ & Span & Keep);auto.
Qed.
End QaHU.

Module QHN.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QaHU QaG.
Definition growing_log_cells (l hp:word 64)(count:N):footprint:=fun a=>
(exists i,List.In i [0;8;16] /\a=(l+n2w i)%w) \/
(w2n hp<w2n a+8 /\w2n a<w2n hp+8*(count+1)).
Definition spare_log_cells (l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma log_slot_from_layout {F}(s:state 64 F)l data hp count cap P:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w cap) ->
(count<cap ->disjoint_cells P (spare_log_cells l data (n2w count))) ->
(count=cap ->w2n hp+16*count<=w2n heap_limit ->disjoint_cells P (growing_log_cells l hp count)) ->
returning_log_slot s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=log_push_entry s l)in *.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(spare_list_slot en z l data (n2w count) (n2w cap) (n2w 8) rv eq_refl eq_refl Base N Cap Lt Run)as(-> & _ & Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_log_slot en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> & Span & Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+ intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+ apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End QHN.

Module Qfq.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QaHU QHN QaG.
Definition vector_words {F}(s:state 64 F) l data count cap:=
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word(n2w count) /\gas_cell s l 16=panSem.Word(n2w cap).
Theorem pushed_log_header {F}(s t:state 64 F) l data hp count cap rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
rv=ValWord(base+n2w count*n2w 8)%w /\vector_words t l base (count+1) capacity /\
(spare=false ->w2n hp+16*cap<=w2n heap_limit).
Proof.
intros M Hp Limit Size Fit (Base & N & Cap) Run;cbn zeta;set(en:=log_push_entry s l)in *.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(spare_list_slot en t l data (n2w count)(n2w cap)(n2w 8) rv eq_refl eq_refl Base N Cap Lt Run)as(-> & Count & Keep).
split;[reflexivity|split;[|discriminate]];unfold vector_words;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold gas_cell;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(full_log_slot_state en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> & B & C & K & Span & _).
unfold vector_words;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qfq.

Module Qo4.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import Qax QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qab Qao QiT Qqw Qch Qdz QcK Qf2 Qju Qck QaP Qga.
Import QbY Qcl QakP.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import QK4 QHN Qfq Qof.
Definition separate_from_output (out base:word 64) bytes:=
(w2n base+bytes<=w2n out \/ w2n out+96<=w2n base) /\w2n base+bytes<=w2n heap_limit.








Example push_excludes_heap_writers:forallb(excluded_entry push_parent_mark Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qo4.

Module QarC.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Definition before_receipt_message:=outside_names(map strlit
["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:
forallb(cut_entry tail_marker message_entry_observer before_receipt_message)(functions guestAst)=true /\
before_cut tail_marker message_entry_observer before_receipt_message QG.entry_call=true /\
before_cut tail_marker message_entry_observer before_receipt_message message_wrapper=false /\
keeps_key sk_key after_init_name message_wrapper=true /\ keeps_key sk_key after_init_name receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wrapper_after_attempt_init {F}(start en:state 64 F):
code start=guest_table ->reached QG.entry_call start message_wrapper en ->
exists st,reached QG.entry_call start initialized_attempt_tail st /\reached initialized_attempt_tail st message_wrapper en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed & Init & Bad & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End QarC.

Module Qbnh.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import Qax Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Definition receipt_writer_observer(p:prog 64):=match p with
|Seq(Call _ f _) _=>bool_decide(f=strlit "htab_set")
|DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get")
|_=>false end.
End Qbnh.

Module QaIB.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import QU Qdf Qdb QmI QaZ Qci QN QT Qcy.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition receipt_tag_address:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition receipt_tagged_pair:=panLang.RStruct[receipt_tag_address;Op asm.Add[loc "w";Const(n2w 1)]].
Definition receipt_plain_pair:=panLang.RStruct[loc "start";loc "w"].
Lemma receipt_tag_result {F} g val(s t:state 64 F) buf w ret:
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "w")w ->
evaluate(Seq(If g(Seq(StoreByte receipt_tag_address val)(panLang.Return receipt_tagged_pair))Skip)
(panLang.Return receipt_plain_pair),s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/
ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(returned_expression _ _ _ _ Run)as R.
cbn[receipt_plain_pair eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as <-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R).
pose proof(returned_expression _ _ _ _ R)as E;pose proof(store_byte_locals _ _ _ _ Put)as L.
left;cbn[receipt_tagged_pair receipt_tag_address eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as <-;reflexivity.
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;
destruct(eval u receipt_tagged_pair);[destruct(_<=?_)|];discriminate Bad.
Qed.

Import Parameters.
Definition receipt_encoding_result(buf:word 64)(yes no:exp 64)ret:Prop:=
yes=receipt_tagged_pair ->no=receipt_plain_pair ->64<=w2n buf ->
exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End QaIB.

Module QbWi.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Definition log_rows := While(Cmp asm.Less(loc "i")(loc "n"))log_entry_body.
Definition row_cursor {F}(s t:state 64 F)base:=mapped t /\exists next,has_word t(strlit "q")next /\
base<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t base.
Theorem completed_log_rows {F}(s t:state 64 F) q:
mapped s ->has_word s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(log_rows,s)=(None,t) ->row_cursor s t (w2n q).
Proof.
intros M Q Fit;apply(normal_while_invariant(fun u=>row_cursor s u (w2n q)) _ log_entry_body).
- reflexivity.
- intros;assumption.
- intros u v(Mu & p & P & Bound & G & Old) Run.
destruct(completed_log_row u v p Mu P (proj2 Bound) Run)as(next & N & Range & Gv & Mem).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition finish_logs:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem encoded_logs_range {F}(s t:state 64 F) dst ret:
mapped s ->has_word s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->
evaluate(function_body guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size /\w2n dst+size<=heapEnd+49 /\ret=ValWord(n2w size) /\globals t=globals s /\older_words s t (w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q & z2 & Read & Run3 & ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in * end.
assert(Du:has_word u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(increment_eval _ _ _ _ Du)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & _ & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq log_rows finish_logs,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(seq_return_after log_rows finish_logs head z3 ret (fun a b w E=>byte_flow_sound log_rows eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Dh:has_word head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:has_word head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply frame_slot_offset;lia).
destruct(completed_log_rows head v base M Q ltac:(lia) Loop)as(Mv & endp & E & Bound & Gv & Mem).
assert(Dv:has_word v(strlit "dst")dst)by(unfold has_word;rewrite(framed_sound(strlit "dst")log_rows eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & R & ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:has_word entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry mid dst payload val Mv De Ee ltac:(lia) Call)as(-> & G & W).
set(size:=header_width(n2w payload)+payload)in *.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn [eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ _ _ _ Result R)as(-> & ->).
pose proof(header_width_bounds(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End QbWi.

Module Qbku.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import QbWi Qdb QmI.
Definition tag_byte_addr:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma optional_receipt_tag {F} g val yes no (s t:state 64 F) buf ret:
has_word s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte tag_byte_addr val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\older_words s t (w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s tag_byte_addr=Some(ValWord buf))by(unfold tag_byte_addr;cbn [eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(byte_write_range _ _ _ _ buf (w2n buf) 1 D ltac:(lia) Put)as(_ & Gl & W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition receipt_bloom_write:=width_call(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition receipt_logs_write:=width_call(strlit "encode_logs")[loc "p";loc "logs"].
Lemma receipt_logs_call {F}(s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(receipt_logs_write,s)=(None,t) ->
exists size,has_word t(strlit "w")(n2w size) /\1<=size /\w2n p+size<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(encoded_logs_range entry z p val M D Fit Run)as(k & Lo & End & -> & G & W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qbku.

Module QaOY.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import QbWi Qdb QmI.
Import Qbku.
Definition finish_receipt_tail(g yes no:exp 64):prog 64:=
Seq receipt_bloom_write(Seq(copy_width "p" "p")(Seq receipt_logs_write(Seq(copy_width "p" "p")
(Seq(finish_at "start" "p")(Seq(If g(Seq(StoreByte tag_byte_addr(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem finished_receipt_result {F}(s t:state 64 F) buf p g yes no ret:
mapped s ->has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(finish_receipt_tail g yes no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf yes no ret /\
(globals t=globals s /\older_words s t (w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returning_sequence receipt_bloom_write _ _ _ _ eq_refl Run)as(a & Bloom & Rest).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest)as(b & Inc & Tail).
destruct(receipt_data_call s a (loc "p")(loc "bloom")(Const(n2w 256)) p M P ltac:(lia) Bloom)as(n & Wa & N & End & Ga & A & La).
unfold string_frontier in End.
assert(Pa:has_word a(strlit "p")p)by(unfold has_word;rewrite La by discriminate;exact P).
pose proof(copy_width_effect "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in *.
assert(B:has_word b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply frame_slot_offset;lia).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(returning_sequence receipt_logs_write _ _ _ _ eq_refl Tail)as(c & Logs & Rest2).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest2)as(d & Inc2 & Tail2).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Bloom M).
destruct(receipt_logs_call b c pb Ma B ltac:(lia) Logs)as(k & Wc & K & Bound & Gc & C & Lc).
assert(Pc:has_word c(strlit "p")pb)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in *.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply frame_slot_offset;lia).
assert(D:has_word d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:has_word d(strlit "start")(buf+n2w 1)%w)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
destruct(returning_sequence(finish_at "start" "p") _ _ _ _ eq_refl Tail2)as(e & Compact & Tag).
destruct(receipt_finish_call d e (loc "start")(loc "p")(buf+n2w 1)%w pd (mapped_preserved _ _ _ _ Logs Ma) Sd D ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Se:has_word e(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite Le by discriminate;exact Sd).
split.
{ intros -> -> Floor.
destruct(receipt_tag_result g (loc "tx_type") e t buf (n2w h) ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists (buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(optional_receipt_tag _ _ _ _ e t buf ret Se Tag)as(Gt & W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End QaOY.

Module QaQD.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Definition receipt_bloom_call:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition receipt_bloom_scope g y no:=DecCall(strlit "bloom") One(strlit "alloc")[Const(n2w 256)]
(Seq receipt_bloom_call (finish_receipt_tail g y no)).
Lemma receipt_bloom_scope_result {F}(s t:state 64 F) hp buf p st pad front g y no ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->
evaluate(receipt_bloom_scope g y no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf y no ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(exact_allocate_binding s t (strlit "bloom")(Const(n2w 256)) _ 256 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Run)as(b & fin & Mb & L & Mem & Hb & Room & Top & Body & Last & _ & G).
destruct(returning_sequence receipt_bloom_call _ _ _ _ eq_refl Body)as(u & Call & Tail).
assert(Ob:has_word b(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:has_word b(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:keccak_scratch_layout b st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Call Mb).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Bloom & _ & ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
destruct(finished_receipt_result _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result & _ & W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(logs_bloom_frame entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High ltac:(lia) ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End QaQD.

Module Qbv0.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Import QaQD QaxE Qbku.
Definition status_arm n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition receipt_status g:=If g(status_arm 1)(status_arm 128).
Lemma status_write {F}(s t:state 64 F)g p:has_word s(strlit "p")p ->
evaluate(receipt_status g,s)=(None,t) ->
locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t (w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(status_arm n,s)=(None,t) ->locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\older_words s t(w2n p)).
{ intros n E;destruct(seq_done _ _ _ _ E)as(u & Put & SetW);destruct(assignment_state _ _ _ _ SetW)as(v & [= <-] & ->).
destruct(byte_write_range (loc "p") _ _ _ p (w2n p) 1 P ltac:(lia) Put)as(L & G & W).
split;[cbn [set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn [receipt_status evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma join_normal_steps {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(receipt_status guard)(Seq(copy_width "p" "p")
(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(copy_width "p" "p")(receipt_bloom_scope g yes no)))).
Theorem receipt_fields_result {F}(s t:state 64 F) buf hp st pad front guard g yes no ret:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result buf yes no ret /\
(forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(seq_return_after(receipt_status guard) _ _ _ _ (fun a b w E=>byte_flow_sound (receipt_status guard) eq_refl a b _ E) Run)as(u & Status & Tail).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail)as(v & Advance & Tail2).
destruct(status_write s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(returning_sequence(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"]) _ _ _ _ eq_refl Tail2)as(x & Word & Tail3).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail3)as(y & Inc & Scope).
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
destruct(receipt_bloom_scope_result y t hp buf _ st pad front g yes no ret (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout Sy Py (proj1 Room) ltac:(lia) ltac:(lia) Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qbv0.

Module QM6.
Import QaIB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Import QaQD QaxE Qbku.
Import Qbv0 Qbl QnO.
Definition receipt_alloc_size:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition nonzero_receipt k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition typed_receipt_pair:=panLang.RStruct[tag_byte_addr;Op asm.Add[loc "w";Const(n2w 1)]].
Definition plain_receipt_pair:=panLang.RStruct[loc "start";loc "w"].
Theorem encoded_receipt_result {F}(s t:state 64 F) hp st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
receipt_encoding_result hp typed_receipt_pair plain_receipt_pair ret /\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & _ & Look & Bound & Alloc & ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b receipt_alloc_size=Some(ValWord w)).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc)as(vs' & pc' & ls' & sh' & val' & mid' & last' & A & _).
change(OPT_MMAP(eval b)[receipt_alloc_size]=Some vs')in A;cbn [OPT_MMAP]in A;destruct(eval b receipt_alloc_size)as[x|]eqn:E;[|discriminate A].
destruct(single_word_value b receipt_alloc_size x eq_refl E)as(w & ->);exists w;reflexivity. }
destruct Size as(size & Sz).
destruct(exact_allocate_binding b last (strlit "buf")receipt_alloc_size _ (w2n size) hp ret Mb Hb Fit (w2n_lt size) ltac:(rewrite n2w_w2n;exact Sz) Alloc)as(c & fin & Mc & Lc & Mcb & Hc & Room & Top & Body & Last & _ & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start & z & Read & Run1 & ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Read & Run2 & ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w & z2 & _ & Fields & ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(receipt_fields_result head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia) Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem encoded_receipt_frame {F}(s t:state 64 F) hp st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(encoded_receipt_result s t hp st pad front ret M H Fit S Run)).
Qed.
End QM6.

Module QavN.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qax Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.
Definition receipt_encoder_entry(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(excluded_entry receipt_encoder_entry Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End QavN.

Module QT1.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import Qaa QbY QjU QiT QaG Qax.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Definition optional_query_entry(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g [panLang.Load One(Op asm.Add[Var Global k;Const n]);_] _) =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16)
|_=>false end.
Definition optional_query_name f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:
forallb(declaration_origin optional_query_entry optional_query_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent optional_query_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
optional_query_entry query=true /\excludes_site(disallowed_parent optional_query_entry(fun _=>false))(fun _=>true)receipt_prefix=true /\
optional_query_entry receipt_prefix=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem receipt_lookup_source {F}(start caller en:state 64 F):
code start=guest_table ->reached QG.entry_call start message_continuation caller ->
reached receipt_prefix caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming optional_query_entry (fun _=>false)optional_query_name Decl Parents receipt_prefix caller en query Cc Good Off At Mark)
as(p & u & Visit & _ & [Bad|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Visit Here Enter)).
Qed.
End QT1.

Module Qarc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda Qbi QU Qa9 QaG Qf3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qae Qwh QbS Qwp QrU Qai QbJ Qsw QpL QfH Qqf.
Import Qw9 QT1 QJ9 QapX QiT Qb6 Qa5 Qay QvP QZI QaL Qbu Qdv Qab QcK Qck Qdz QakP Qch.
Lemma receipt_decoder_output_args {F}(s:state 64 F) args b ls rt dst:
code s=guest_table ->has_word s(strlit "a")dst ->calls_here decode_call(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.
End Qarc.

Module Qcao.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaM Qax Qbc Qbq.
Import Qbt QeR Qag Qan.
Section LeafPrefix.
Variables (leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else if mark p &&leaf_mark p then true else match p with
|Dec _ _ _ b=>leaf_prefix_check b
|Seq a b=>leaf_prefix_check a &&leaf_prefix_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>leaf_prefix_check a &&leaf_prefix_check b
|DecCall _ _ f _ b=>allow f &&callee f &&leaf_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall (s u:state 64 F) q,~child_run p s q u.
Theorem leaf_prefix_sound p:leaf_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];
try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end;
[apply andb_true_iff in Marked as(_ & Childless);destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & _)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);
try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Paid) & Rest);inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qcao.

Module QvS.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qag Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qax Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.
Import QaCq QavN Qcp Qbl Qqw Q4J Qcao Qbt QeR Qt5 QaC Qaj QgX Qv9.
 
Definition field_store_mark (p:prog 64):=match p with panLang.Store _ (RField i (Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0 ||N.eqb i 1)|_=>false end.
Definition outside_receipt f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48]
|_=>false end.
Definition pre_leaf p:=counter_store p ||field_store_mark p ||arithmetic_read_only receipt_reader p.
Definition pre_callee f:=receipt_reader f ||receipt_division f ||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:
forallb(excluded_entry field_store_mark outside_receipt)(functions guestAst)=true /\
leaf_prefix_check field_store_mark field_store_mark outside_receipt pre_leaf pre_callee receipt_prefix=true /\
field_store_mark(panLang.Store(receipt_field_address false)(receipt_field_source false))=true /\
field_store_mark(panLang.Store(receipt_field_address true)(receipt_field_source true))=true /\
keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma counter_shape p:counter_store p=true ->exists n o args,
p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n [0;8;16;48].
Proof.
unfold counter_store;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n & In & Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:receipt_encoder_entry(function_body guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:incorporation_factory(function_body guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma encoder_no_error {G}(u:state 64 G) args ls rt err v:code u=guest_table ->
QJ.entry_call u (strlit "encode_receipt") args (function_body guestFn_encode_receipt) ls rt ->
evaluate(function_body guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed & Roots).
assert(Member:receipt_family_member(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(excluded_body _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(closed_exception_free _ _ Closed (function_body guestFn_encode_receipt,set_locals ls(dec_clock u)) Cu Good err v E).
Qed.
Lemma field_store_typed {G}(s u:state 64 G) a e v:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) u ->
field_store_mark(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn [field_store_mark]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(typed_receipt_store s u receipt_first _ _ v C At eq_refl V).
- exact(typed_receipt_store s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:pointer_property(above_floor(w2n out+96))s.
Hypothesis Sponge:receipt_sponge s out.
Hypothesis Front:w2n sponge_frontier<=w2n bo.
Lemma field_counter_leaf p:counter_store p=true ->preserves_phrase receipt_prefix s field_word p.
Proof.
intros K u r v At Live W _.
destruct(counter_shape p K)as(n & o0 & l0 & -> & In).
assert(Small:n<=48)by(cbn [List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn [List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked)))) At))as Name.
rewrite Bo in Name.
unfold field_word in *;rewrite <-Live.
pose proof(gas_address_eval u (strlit "bo") bo n Name) as A;unfold gas_addr in A.
set(e:=Op o0 l0:exp 64)in *.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word u _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
Qed.

Lemma field_word_same(x y:state 64 F):memory_globals y=memory_globals x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma word_below_out a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out /\w2n sponge_frontier<=w2n a.
Proof. intros ->;rewrite frame_slot_offset by lia;lia. Qed.
Lemma field_list_invocation p args:calls_here p (strlit "lst_new") args ->preserves_invocation receipt_prefix s field_word p (strlit "lst_new") args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re list_entry_marked)as(hp & Heap & Low & Limit).
unfold field_word in *;rewrite(fresh_list_keeps_cell en v hp r (bo+n2w 32)%w (path_mapped _ _ _ _ M Re) Heap Limit ltac:(pose proof(word_below_out _ eq_refl);lia) E).
exact Live.
Qed.
Lemma encoder_entry_keys en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge (strlit "keccak_st") ltac:(cbn;auto))as(_ & Q & T)|destruct(fixed_receipt_sponge (strlit "keccak_pad") ltac:(cbn;auto))as(_ & Q & T)];exact(proj2(reached_keeps_key _ _ T _ s _ en (proj1 M) Q Re)).
Qed.
Lemma encoder_entry_layout en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Re (S & P & Rest);destruct(encoder_entry_keys en Re)as(K1 & K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma encoder_entry_heap en:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
exists hp,heap_ptr_at en hp /\w2n out+96<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros Re;destruct(observed_output_floor receipt_encoder_entry receipt_prefix s en (function_body guestFn_encode_receipt) _ receipt_encoder_observed (proj1 M) receipt_heap_track Floor Re encoder_entry_marked)as(hp & H & Low & Hi).
exists hp;auto.
Qed.
Lemma encoder_return_keeps en v rv:reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(encoder_entry_heap en Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout en Re (proj2 Sponge))as Actual.
destruct(word_below_out _ eq_refl)as(Top & Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(encoded_receipt_frame en v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E (bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in *;rewrite Same;exact Live.
Qed.
Lemma field_encoder_invocation p args:calls_here p (strlit "encode_receipt") args ->preserves_invocation receipt_prefix s field_word p (strlit "encode_receipt") args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- exact(encoder_return_keeps _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Lemma field_division_invocation p f args:receipt_division f=true ->preserves_invocation receipt_prefix s field_word p f args.
Proof.
intros Div;unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *.
unfold field_word in *;rewrite <-Live.
refine(run_memory_cell b entry _ Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem field_word_at_store:
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s field_word p (strlit "create_ether") args) ->
(forall p,field_store_mark p=true ->preserves_phrase receipt_prefix s field_word p) ->
forall high u,reached receipt_prefix s (panLang.Store(receipt_field_address high)(receipt_field_source high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed & Check & Low & High & _).
refine(leaf_prefix_sound field_store_mark field_store_mark outside_receipt pre_leaf pre_callee receipt_prefix s field_word field_word_same _ _ Closed _ receipt_prefix Check s _ u (proj1 M) (reached_root _ _) Init At _).
- intros p Leaf;unfold pre_leaf in Leaf;destruct(counter_store p)eqn:K;[exact(field_counter_leaf p K)|].
destruct(field_store_mark p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only receipt_reader p=true)in Leaf;cbn [orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf w v r (path_code _ _ (proj1 M) _ _ Aw) Ev)as Data.
exact(field_word_same w v Data Live).
- intros p f args Allow Here;unfold pre_callee in Allow.
destruct(receipt_reader f)eqn:R.
{ intros w b ls rt r v Aw Live (vs & A & L & Tick) Ev Good.
pose proof(path_code _ _ (proj1 M) _ _ Aw)as Cw;rewrite Cw in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock w)) v r Cw Ev)as Data.
exact(field_word_same _ v Data Live). }
destruct(receipt_division f)eqn:Dv;[exact(field_division_invocation p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn [orb]in Allow;apply existsb_exists in Allow as(k & In & Ek);apply bool_decide_spec in Ek;subst f.
cbn [List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+ exact(Create p args Here).
+ exact(field_list_invocation p args Here).
+ exact(field_encoder_invocation p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.

Definition field_destinations:=forall a e w dst,reached receipt_prefix s (panLang.Store a e) w ->field_store_mark(panLang.Store a e)=true ->
field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma field_store_leaf:field_destinations ->forall p,field_store_mark p=true ->preserves_phrase receipt_prefix s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in *;rewrite <-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A in E;injection E as _ <-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity].
destruct(field_store_typed s w e e0 val (proj1 M) At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite A,V in E;cbn [ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem field_word_to_store:
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s field_word p (strlit "create_ether") args) ->
field_destinations ->
forall high u,reached receipt_prefix s (panLang.Store(receipt_field_address high)(receipt_field_source high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(field_word_at_store Create (field_store_leaf Dest)). Qed.
End Field.
End QvS.

Module QbpI.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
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

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Definition frame_window (frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a /\w2n a+8<=hi.










 


 
End QbpI.

Module Qpz.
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
Import QT QN Qad Qae QbT QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaCW QaW Qa1.
Import list.
Import QaN2 QJ Qah Qij Qax Qju Qcd Qcv Qm8 QcC QaP QbR Qc2 Qan Qao ProtectedGlobal QbK QaL Qau.
Import extra.
Import Parameters.
Import QhX Qis Qkt QpY QG Qa1 Qk2 Qao.
Import QcJ Qcc QcN Qbi Qaf.
Import Qhc QdW Qbb Qbr QaV Qob Qch Qbv QfZ QcK Qck Qdv Qai QiO Qio Qdz Qap Qay QbG Qamr Qae QQ Qa5 QaY Qab Qbq QaO Qbc QbW Qaa.
Local Opaque guestAst.
 
Theorem observed_block_allocation {F} mark site (start en:state 64 F) lower :
(forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output QG.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qcd.writer_family)(functions guestAst)=true /\
excludes_site mark Qcd.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start site en -> lower<=clock en ->
exists bo initial,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
reached QG.entry_call start output_init initial /\heap_ptr_at initial bo /\reached output_init initial site en.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark) M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(q & s & K & At & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
exists bo,s;split;[|exact(conj At(conj (proj1 Ps) Path))].
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq allocate_output(Seq clear_output output_tail))s site en)in Path.
change(mark(Seq allocate_output(Seq clear_output output_tail))=false)in NoInit.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Writers _ _ _ _ (proj1 Ms) Xa R)as X;congruence. }
destruct(reach_first _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(excluded_reach _ _ T _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Ex Tail)as X;congruence. }
match goal with Run:evaluate(allocate_output,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space) end.
match goal with Run:evaluate(clear_output,_)=(None,_) |- _ =>
pose proof(clearing_block_globals _ _ bo (child_code _ _ _ _ (proj1 Ms) Edge) B
(proj1(proj2(proj2(proj2(proj2(proj2 Os)))))) ltac:(pose proof(w2n_lt(heap_next bo (n2w 88)));lia) Run)as G end.
pose proof(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Edge2)as Ct.
rewrite(proj2(reached_keeps_key _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qpz.

Module QaN9.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import QarC QcK Qck QaE QfE.
Definition receipt_journal {F}(s:state 64 F)(out:word 64):=exists log,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\w2n log+journal_bytes<=w2n out.
End QaN9.

Module QbC4.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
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

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QbG QcN QES Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
 
Import Qpz QfE QaN9.
Import SourceSemantics.
Import QcL QkX Qt2 Qbb Qbr.
Theorem initialized_state_record_before_output input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start output_init s ->heap_ptr_at s bo ->
exists bs,w2n bs+80<=w2n bo /\forall p u,reached output_init s p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & Bs & Slot & Low & Gap & End & Rep).
assert(Floor:pointer_property(above_floor(w2n bs+80))st)by(exists hp;split;[exact Heap|lia]).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n bs+80)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists bs;split;[exact Bound|intros p u Path].
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 QkX.block_pointer_after_init) _ _ _ _ C
(proj2 QkX.block_pointer_after_init) (reached_trans _ _ _ _ _ _ Sub Path))) Bs).
Qed.
End QbC4.

Module QMJ.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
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

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QbG QcN QES Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
 
Import Qpz QfE QaN9.
Import SourceSemantics.
Import QcL QkX Qt2 Qbb Qbr.
Import QbC4 QCF QJN.
Theorem initialized_output_key_floor input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start output_init s ->heap_ptr_at s bo ->start_key_before start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st output_init s D Reach Sub)as(key & bs & Key & B & Low).
destruct(initialized_state_record_before_output input ctxt s0 k s bo D M At H)as(bs' & Fit & Glob).
rewrite(Glob _ _ (reached_root _ _))in B;injection B as <-.
intros other G;fold start in Key;rewrite Key in G;injection G as <-;lia.
Qed.
End QMJ.

Module QMY.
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

Local Example receipt_tail_slots:
forallb(fun k=>keeps_local k receipt_tail &&nobind k receipt_tail)
[strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.

Import QbLI.
Theorem reached_execution_builder_arrays input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall u w,reached QG.entry_call start receipt_alloc u ->has_word u(strlit "ntx")w ->exists n,n<=2^32 /\n2w n=w) ->
reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached QG.entry_call start receipt_alloc source /\reached QG.entry_call start receipt_tail rows /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(prefix_before_calls_sound _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
pose proof(reached_trans _ _ _ _ _ _ En At)as Pub.
destruct(reached_array_publication_locals start u M B Sites Pub)
as(bo & tx & w & rc & (init & Begin & BoHeap) & Tx & N & Bo & Dom & Slot & Gap & Fit & Hp & Cap).
pose proof(initialized_output_key_floor input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n & Bound & <-).
destruct(lreach_deccall _ _ _ _ _ _ _ _ To)as[(-> & _)|(body & ls & rt & val & z & Enter & Run & Sh & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs & Args & Look & Tick).
assert(Ret:rt=One)by exact(proj2(proj2(mapped_call_signature u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Pub) alloc_lookup_fields Look))).
assert(Edge:reached QG.entry_call start receipt_tail(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(count_bytes_read u vs Args)as(arg & A & ->).
unfold has_word in A;rewrite N in A;injection A as <-.
destruct(entry_locals u _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Pub)
alloc_lookup_fields Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (array_bytes(n2w n)) val
(path_code _ _ (proj1 M) _ _ Pub) eq_refl Run)as(ptr & P0 & Space & Limit & -> & Mem & G)end.
change(heap_ptr_at u ptr)in P0;unfold heap_ptr_at in Hp,P0;rewrite Hp in P0;injection P0 as <-.
specialize(Space Cap).
assert(Bytes:w2n(array_bytes(n2w n))=16*n+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in * end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(lreach_lkeep key receipt_tail rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(heap_next rc(array_bytes(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold has_word;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold heap_ptr_at;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QMY.

Module QbpJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaXu QMY QJN QkD Qan QJ Qaf Qa7 QG Qak QQ Qdg QeP Qai QU Qav Qaj Qad QT QN Qau QY Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem initialized_execution_array_rows input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached QG.entry_call start receipt_alloc source /\reached QG.entry_call start receipt_tail rows /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites En Path Here.
refine(reached_execution_builder_arrays input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
intros u w Pub N;destruct(timed_validation_count start u w M Pub N)as(s & si & AtS & Late & Si & Transfer).
destruct(initialized_timed_payload_count input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)
as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & n & Bound & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold gas_cell in Stored;rewrite Word in Stored;injection Stored as <-.
exists n;auto.
Qed.
Theorem initialized_execution_arrays input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached QG.entry_call start receipt_alloc source /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites En Path Here.
destruct(initialized_execution_array_rows input ctxt s0 k en site caller args D Sites En Path Here)
as(u & rows & tx & rc & n & top & Pub & _ & Rest & All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End QbpJ.

Module QLL.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qbb QbB QaV.
Import words.
Import Qch Qdz Qcd.
Import Qbi QbG Qbr QaV.
Import QfZ Qdv Qai QiO Qio Qamr Qay Qae QQ QcK Qck Qa5 Qax Qan QaY Qab Qbq QaO Qbc QiE QgY Qtf Qfq Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition block_list_key (receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition block_list_args:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition block_list_mark receipt (p:prog 64):=match p with
|DecCall k One f [Const w;Const n] _=>bool_decide(k=block_list_key receipt) &&
bool_decide(f=strlit "lst_new") && bool_decide(w=n2w 8) &&bool_decide(n=n2w 16)
|_=>false end.
Definition list_tail_check(p:prog 64):=match p with DecCall _ _ _ _ q=>output_tail_floor_check q|_=>false end.
Definition heap_list_family:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,
forallb(cut_entry(block_list_mark receipt)message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut(block_list_mark receipt)message_alloc_head before_block_output QG.entry_call=true /\
before_cut(block_list_mark receipt)message_alloc_head before_block_output message_wrapper=false /\
forallb list_tail_check(guest_sites(block_list_mark receipt)QG.entry_call)=true /\
forallb(excluded_entry message_alloc_head heap_list_family)(functions guestAst)=true /\
forallb(excluded_entry(block_list_mark receipt)arena_family)(functions guestAst)=true /\
forallb(excluded_entry(block_list_mark receipt)init_only)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma block_list_syntax receipt p:block_list_mark receipt p=true ->exists tail,
p=DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail.
Proof. destruct p;try discriminate;unfold block_list_mark;repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K & N) & W) & Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition initial_vector_entry {F}(s:state 64 F):=set_locals
((FEMPTY |+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma block_list_entry {F}(s:state 64 F)b ls rt:
code s=guest_table ->QJ.entry_call s(strlit "lst_new")block_list_args b ls rt ->
b=function_body guestFn_lst_new /\set_locals ls(dec_clock s)=initial_vector_entry s.
Proof.
intros C(vs & A & L & _);injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;split;reflexivity|discriminate L].
Qed.

Local Opaque guestAst guest_table guest_sites message_wrapper.
Theorem initial_block_list_before_message {F} receipt (start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start message_wrapper en ->lower<=clock en ->
exists tail s ret l data hp,
reached QG.entry_call start (DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail)s /\
evaluate(function_body guestFn_lst_new,initial_vector_entry s)=(Some(panSem.Return(ValWord l)),ret) /\
heap_ptr_at s l /\
reached QG.entry_call start tail(set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret)) /\
vector_words ret l data 0 16 /\ w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\
reached tail(set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret))message_wrapper en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed & Root & Bad & Tails & Ex & NoArena & NoInit).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(cmd & s & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(block_list_syntax _ _ Mark)as(tail & ->).
pose proof(path_code _ _ (proj1 M) _ _ Seen)as C.
assert(A:guest_arenas s).
{ eapply(paired_source_arena (block_list_mark receipt) start s _ lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(l & fp & sp & Ptr & Ord).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
pose proof(excluded_body _ _ Ex _ _ _ _ _ _ C H (eq_refl:heap_list_family(strlit "lst_new")=true))as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ C Edge) No Rest)as X;
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct(block_list_entry _ _ _ _ C H)as(Body & State);subst;rewrite State in * end.
match goal with Run:evaluate(function_body guestFn_lst_new,initial_vector_entry s)=(Some(panSem.Return ?rv),?ret) |- _ =>
destruct(heap_list_vector_storage (initial_vector_entry s) ret l rv C (proj1 Ptr)(proj1(proj2 Ord)) Run)
as(esz & cap & Esz & Cap & Next & Room & -> & Header & Words);
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;
injection Esz as <-;injection Cap as <-;
set(data:=heap_next l(n2w 24))in *;set(next:=heap_next data(n2w 128))in *;
change(heap_ptr_at ret next)in Next;change(w2n data+128<=w2n next<=w2n heap_limit)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in * end.
assert(Floor:pointer_property(above_floor(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
destruct(observed_output_floor _ _ _ _ _ _ Writers (child_code _ _ _ _ C Edge) Tails Floor Rest Yes)as(hp & Heap & Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End QLL.

Module QB9.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qbb QbB QaV.
Import words.
Import Qch Qdz Qcd.
Import Qbi QbG Qbr QaV.
Import QfZ Qdv Qai QiO Qio Qamr Qay Qae QQ QcK Qck Qa5 Qax Qan QaY Qab Qbq QaO Qbc QiE QgY Qtf Qfq Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QLL QkD Qws Qcp QaC QY Qaj QaM QaB Qah Qba.
Definition receipt_alloc_mark(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition publish_receipt_array:=Store(gas_addr(strlit "bo")32)(Var Local(strlit "rcs")).
Definition after_receipt_array:=match receipt_tail with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:
forallb(cut_entry receipt_alloc_mark message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut receipt_alloc_mark message_alloc_head before_block_output QG.entry_call=true /\
before_cut receipt_alloc_mark message_alloc_head before_block_output message_wrapper=false /\
guest_sites receipt_alloc_mark QG.entry_call=[receipt_alloc] /\
forallb(excluded_entry receipt_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry receipt_alloc_mark init_only)(functions guestAst)=true /\
output_tail_floor_check receipt_tail=true /\
receipt_tail=Seq publish_receipt_array after_receipt_array.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QB9.

Module QbpK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qch Qcd Qck QB9 QkD Qax QG Qa7 Qan QJ Qa5 Qad Qae QN.
Open Scope N_scope.
Local Definition builder_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(excluded_entry builder_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem execution_descriptor_frontier {F}(rows caller:state 64 F)site args top:
code caller=guest_table ->lreach receipt_tail rows site caller ->calls_here site(strlit "build_mpt_indexed")args ->
heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
exists mark,heap_ptr_at caller mark /\w2n top<=w2n mark<=w2n heap_limit.
Proof.
intros C Path Here Hp Fit.
assert(P:=lreach_reached _ _ _ _ Path).
assert(C0:code rows=guest_table)by(rewrite <-(reached_code _ _ _ _ P);exact C).
assert(On:builder_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
refine(observed_output_floor builder_site receipt_tail rows caller site (w2n top) outside_writers C0
ltac:(pose proof receipt_array_cuts;tauto) _ P On).
exists top;split;[exact Hp|lia].
Qed.
End QbpK.

Module QaUC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbpJ QbpK QJN QaMv QkD QIG QfC Qd6 Qad Qae Qaf Qan Qa7 QdS QU QG Qdg QJ QT Qao QN Qak Qci.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma mapped_three_args {A B}(f:A->option B) x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.

Definition execution_array_values {F}(start:state 64 F):=forall en site caller key root arr n mark,
reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
calls_here site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
has_word caller key arr ->has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
heap_ptr_at caller mark ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values caller arr mark n.

Definition execution_withdrawal_entry {F}(start:state 64 F):=forall en site caller args ls,
reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
Some args=List.nth_error execute_builder_args 2 ->execution_index_inputs start(set_locals ls(dec_clock caller)).

Theorem populated_execution_builder_inputs input ctxt s0 k en site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->
reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
(Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1) ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(initialized_execution_arrays input ctxt s0 k en site caller args D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & TxOrder & RcOrder & Bound & TxRoom & RcRoom & Fit & Hp).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ Cs _ _ En) Path).
destruct(execution_descriptor_frontier rows caller site args top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->
args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->execution_index_inputs start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:has_word caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:start_key_before start arr)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];lia).
assert(V:indexed_descriptor_values caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(mapped_three_args (eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)
_ _ _ Ar N Args)as(out & A).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold indexed_descriptor_call;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build (strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build (strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem execution_entries_from_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->execution_withdrawal_entry start ->execution_index_entries start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(populated_execution_builder_inputs input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(populated_execution_builder_inputs input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End QaUC.

Module Qbkv.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaBU QbQH Qbkt QbQI QaUC Qb3 QIG QJN QaG Qad Qaf QN QT QJ Qa7 Qan Qae QU Qdy QdS QG Qdg QQ Qav Qao Qak Qap.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_final_builder_suffix input ctxt s0 k block s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->
reached QG.entry_call start block_body block ->lreach block_body block tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\start_key_before start a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(execution_two_roots_before_bloom block s caller site args hp frame C Start Trail Here Which H0 Limit Held)
as(b & top & AtB & R & Hb & Before & Cap & Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ L))as Call.
eapply(execution_discard_builder_frame input ctxt s0 k u z x y (strlit key) dst mark frame D Sites Call).
- intros ls En;eapply(populated_execution_builder_inputs input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(bloom_allocation_to_withdrawal_builder start b caller site args top frame M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ AtB)) R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front & _ & Old);split;[exact Front|lia].
Qed.
End Qbkv.

Module Qbkw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbzi QaWj QbY Qaf Qan QG Qa7 QJ Qax QN QT Qdy.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(declaration_origin builder_shape builder_named)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import QdS Qa2L QfC Qd6 Qad QcL Qfu Qae QU.
Import QIG QaBU Qb3.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_tx_output_owner {F}(start s caller:state 64 F)site args:
code start=guest_table ->reached QG.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->
exists block,reached QG.entry_call start block_body block /\lreach block_body block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(activation_split _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ (lexical_route_append _ _ _ _ _ _ Local Trail) Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ (lexical_route_append _ _ _ _ _ _ Local Trail) Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 ProofBatch0059.QIG.lists_checked) in M.
destruct ProofBatch0059.QIG.declarations as(B & S);destruct ProofBatch0059.QIG.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=block_body)by(unfold block_body;congruence);subst pc;eauto.
Qed.
End Qbkw.

Module Qbkx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qej QaSt Qau3 Qf7 Qbr Qbb Qe7 Qaa QJ Qaf Qan Qax QaV QG QeL QaM Qce Qag QT QN QU Qci Qbc Qmd QY Qcp Qdc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa0 QaPJ.
Import SourceSemantics.
Import QaVo QdU QcL Qap Qad Qae Qd6 Qfu QfC QbvL Qak QfX.
Import QbvP QaXr QZ Qa31.
Import QjX QcJ.
Import QbpH Qdg QdS Qb3.
Import QbQF QaWk QbpD QeL QQ Qav Qao Qau QU Qdb QbcN Qa6P QJN Qa7.
Import extra.
Lemma payload_count_after_scratch input ctxt s0 k en si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
w2n sponge_frontier<=w2n(pl0+n2w 56)%w /\ start_key_before start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_input_before_payload input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & _ & Keys).
assert(Cap64:w2n heap_limit+56<dimword 64)by(vm_compute;reflexivity).
unfold start_key_before;rewrite frame_slot_offset by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem builder_count_after_scratch input ctxt s0 k block site caller args pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->has_word caller(strlit "pl")pl ->
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\start_key_before start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller D Sites At (lreach_reached _ _ _ _ Path))
as(rows & arr & n & hdr & mark & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & en & si & p & Header & Si & Obj & _ & _ & InSi & InObj & _).
pose proof(builder_payload_local block caller site args si p InSi InObj Path Here)as Pc.
unfold has_word in Pc;rewrite Pl in Pc;injection Pc as <-.
exact(payload_count_after_scratch input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import QK9 QaG Qd6 Qe0.
Lemma withdrawal_frame_cells_after_scratch {F}(start:state 64 F) pl arr mark n:
w2n sponge_frontier<=w2n(pl+n2w 56)%w ->start_key_before start(pl+n2w 56)%w ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->
forall a,cells(execution_withdrawal_frame pl arr mark n)a ->
w2n sponge_frontier<=w2n a /\ start_key_before start a /\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a /\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j & J & [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite (frame_slot_offset arr (16*j)) by(pose proof(w2n_lt mark);lia);lia.
- unfold tx_length_cell;rewrite (frame_slot_offset arr (16*j+8)) by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End Qbkx.

Module QtU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaBU QkD Qb0 QLF QaL Qbu Qb6 Qag Qa7 QdS Qdy Qan QJ.
Open Scope N_scope.
Fixpoint first_mark_before_call (mark:prog 64->bool) name p:option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q=>first_mark_before_call mark name q
|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q
|Seq a b=>match allcalls name a with []=>first_mark_before_call mark name b|_=>None end
|_=>None end.
Lemma first_mark_run {F} mark name p q(s u:state 64 F)target args:
first_mark_before_call mark name p=Some q ->lreach p s target u ->calls_here target name args ->
exists mid,caller_path mark q mid p s /\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;
lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;
try solve[injection Check as <-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
+ pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+ destruct(IHp2 _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
+ destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+ inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma caller_path_lexical {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply lexical_route_append;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End QtU.

Module QaWm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaBU QkD Qb0 Qch Qcd Qck Qdz Qax QJ Qad Qae QN QaP.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:
forallb(excluded_entry(bind_key(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:output_tail_floor_check beacon_call_site=true.
Proof. vm_compute;reflexivity. Qed.
Theorem txroot_preserves_beacon_floor {F}(s t:state 64 F)low:
code s=guest_table ->allocated_through low(globals s) ->reached beacon_call_site s tx_root_allocation t ->
exists hp,heap_ptr_at t hp /\low<=w2n hp<=w2n heap_limit.
Proof.
intros C Floor Path;exact(observed_output_floor (bind_key(strlit "txroot")) beacon_call_site s t tx_root_allocation low
txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End QaWm.

Module Qbky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcN Qbev Qbew Qb0 QK9 QaG Qfu Qad QZ Qe0 Qd6 Qf9 QaWl QaHl Qap QcJ Qaa QJ Qan Qa7 Qb3 Qdg QQ QG QaP Qak Qav Qao QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qch Qcd Qck Qdz Qax QJD QIG QfC QeF Qaf Qaa QdS Qa5 QT Qav Qao.
Import Qa6P QbcO QJN QY Qaj Qci Qdb QaG.
Local Lemma mapped_second {A B}(f:A->option B) x y z vs:
OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.

Theorem execution_withdrawal_entry_from_counted_frame input ctxt s0 k block site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
(forall t bo pl arr n mark,reached block_body block beacon_call_site t ->lreach beacon_call_site t site caller ->
has_word caller(strlit "pl")pl ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->allocated_through(w2n bo+88)(globals t) ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(execution_withdrawal_frame pl arr mark n)mark ->
holds(execution_withdrawal_frame pl arr mark n)(memory t) ->holds(execution_withdrawal_frame pl arr mark n)(memory caller)) ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(counted_withdrawals_at_beacon input ctxt s0 k block site caller args D Sites At Path Here)
as(t & bo & pl & arr & n & mark & Reach & Tail & Pl & Ptr & Bound & Fits & Room & Gap & Order & Bo & Floor & Below & Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_ & CountWord & Values).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=guest_table)by exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ At Reach)).
pose proof(lreach_reached _ _ _ _ Tail)as Rest.
assert(On:QbcO.at_index_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct QbcO.frontier_checks as[Outside Flow].
destruct(observed_output_floor _ beacon_call_site t caller site (w2n bo+88) Outside Ct Flow Floor Rest On)as(top & Hp & High).
change(Some args=Some[Var Global published_withdrawals_key;header_load(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs & A & Look & Tick).
destruct(mapped_second _ _ _ _ _ A)as(value & Read).
destruct(scalar_load_word _ _ _ Read)as(w & ->).
destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X;rewrite Pl in X;injection X as <-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold gas_cell in W;rewrite CountWord in W;injection W as <-.
destruct(QbcO.three_builder_arguments (eval caller) (Var Global published_withdrawals_key) (header_load(strlit "pl")56) (Var Local(strlit "wroot")) _ _ _ Ptr Read A)as(out & Args).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ (path_code _ _ Ct _ _ Rest) builder_decl Enter Args)as(_ & ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(descriptor_values_frame caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End Qbky.

Module QJ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q2L QdL QeX Qac QaG Qjj QN QJ QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition memory_only_control (p:prog 64):=match p with Assign Global _ _=>true|_=>fee_primitive p end.
Lemma memory_only_control_sound {F} root(start:state 64 F)frame p:
memory_only_control p=true ->normal_frame root start (fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply primitive_frame_control];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as <- <-;exact Held.
Qed.
Fixpoint returning_memory_reader (depth:nat) f:bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with
|O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (p,_))=>checked_frame_control memory_only_control (returning_memory_reader d)p|None=>false end end.
Lemma returning_memory_reader_sound {F} root(start:state 64 F)frame depth:
code start=guest_table ->returning_frame_calls root start (fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP guest_table f)as[[args [b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start _ C memory_only_control (returning_memory_reader d) IH
(memory_only_control_sound root start frame) b Safe s t _ R Run Logic.I).
Qed.
End QJ5.

Module Qa7T.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ5 QdL QeX QaL QJ QN Qaf Qac QaG Qan QtU QkD Qb0 QaBU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint prefix_frame_check (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_frame_check mark allow q
|Seq a b=>checked_frame_control memory_only_control allow a &&prefix_frame_check mark allow b
|DecCall _ _ f _ q=>allow f &&prefix_frame_check mark allow q
|_=>false end.


Definition beacon_writing_helpers:=List.map strlit
["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition beacon_writer f:=existsb(fun k=>bool_decide(f=k))beacon_writing_helpers.
End Qa7T.

Module Qbzj.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa7T QaWm Qb0 QG QN QT QJ Qaf Qan Qa7 Qab QQ Qdg QeP Qai Qdv Qja QaP QaG Qad Qcd Qck Qdz Qax QdL Qac Qap QcB Qao Qav Qak QbJ QiE QgY Qay Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition fresh_tx_body_mark(p:prog 64):=match p with
|Seq(panLang.Call(Some(Some(Global,k),None)) f [Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc")
|_=>false end.
Local Example fresh_tx_exclusions:
forallb(excluded_entry fresh_tx_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry fresh_tx_body_mark init_only)(functions guestAst)=true /\
forallb(excluded_entry fresh_tx_body_mark Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem beacon_fresh_transaction_frame input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start beacon_call_site b ->
allocated_through low(globals b) ->reached beacon_call_site b(function_body guestFn_state_fresh_tx)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct fresh_tx_exclusions as(A & I & W).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_body_mark start s (function_body guestFn_state_fresh_tx) 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(observed_output_floor fresh_tx_body_mark beacon_call_site b s (function_body guestFn_state_fresh_tx) low W C
QaWm.beacon_tracks_floor Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(heap_ptr_at s hp)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame (memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(fresh_transaction_preserves s t ret a (path_mapped _ _ _ _ M R) Run mark fp sp Ptr O ltac:(lia))as(next & _ & _ & _ & Same);exact Same.
Qed.
End Qbzj.

Module Qb2M.
Import finite_map.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa7T QaWm Qb0 QG QN QT QJ Qaf Qan Qa7 Qab QQ Qdg QeP Qai Qdv Qja QaP QaG Qad Qcd Qck Qdz Qax QdL Qac Qap QcB Qao Qav Qak QbJ QiE QgY Qay Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbzj QaL QkD QaBU.
Definition other_beacon_writer f:=beacon_writer f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qb2M.

Module QJY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ5 QdL QeX QaL QJ QN Qaf Qac QaG Qan QtU QkD Qb0 QaBU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint contextual_prefix_check (special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>contextual_prefix_check special mark allow q
|Seq a b=>checked_frame_control special allow a &&contextual_prefix_check special mark allow b
|DecCall _ _ f _ q=>allow f &&contextual_prefix_check special mark allow q
|_=>false end.
Theorem contextual_prefix_sound {F} root(start:state 64 F)frame special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->normal_frame root start (fun st=>holds frame(memory st))p) ->returning_frame_calls root start (fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(checked_normal_frame_control root start _ C special allow Calls Special
a Head s mid None (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply reached_child;[exact At|eapply continuation_run;eassumption].
+ pose proof H0 as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import Qa7T Qb2M QlE.
Definition literal_ancestor(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)
|_=>false end.
Lemma literal_ancestor_exact p:literal_ancestor p=true ->p=history_ancestor_call.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[literal_ancestor];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition contextual_memory p:=literal_ancestor p ||memory_only_control p.
Definition seven_beacon_writers f:=other_beacon_writer f && negb(bool_decide(f=strlit "track_ancestor_access")).
Definition contextual_allows f:=seven_beacon_writers f || bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check contextual_memory (bind_key(strlit "txroot")) contextual_allows beacon_call_site=true.
Proof. vm_compute;reflexivity. Qed.
End QJY.

Module QcOw.
Import QaHl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qej QaSt Qau3 Qf7 Qbr Qbb Qe7 Qaa QJ Qaf Qan Qax QaV QG QeL QaM Qce Qag QT QN QU Qci Qbc Qmd QY Qcp Qdc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa0 QaPJ.
Import SourceSemantics.
Import QaVo QdU QcL Qap Qad Qae Qd6 Qfu QfC QbvL Qak QfX.
Import QbvP QaXr QZ Qa31.
Import QjX QcJ.
Import Qej Qah QbpD QaWk QbpH Qdb Qau Qav Qao QbQF QdS QcwG Qab QQ.
Import extra.
Lemma decoded_payload_before_block_record input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & Bs & Before).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qaz.
Theorem returned_withdrawals_after_block_key input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs /\w2n bs+80<=w2n arr0 /\w2n(block_key_address bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(decoded_payload_before_block_record input ctxt s0 k h si pl D To Si Obj)as(bs & Block & RecordLow).
destruct(late_digest_before_withdrawals true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & arr & R & W & Hd & Up & _).
rewrite Array in W;injection W as <-.
destruct Table as(bs1 & tab & B & _ & _ & Gap & Fit & _);rewrite Block in B;injection B as <-.
destruct(reached_header_block_tables input ctxt s0 k h D To)as(bs2 & hp & Name & Heap & KeyEnd & _).
rewrite Block in Name;injection Name as <-.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists bs;split;[|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia].
rewrite(run_keeps_key _ _ (proj1 Qej.block_pointer_after_init)(payload_header_body,_) (proj1 Me) eq_refl _ _ Run);exact Block.
Qed.
End QcOw.

Module QcwJ.
Import Qa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qan QbY Qax Qb3 Qbsl Qcl Qcy.
Import QaA QE5 Qa0 QkD.
Import QaHT QaGS Qcku Qcam QbQE QG Qdg Qfu Qd6 QcL QaP Qap Qad Qaf QeL Qfg Qaa Qak Qav Qdb QaHl QaWl QkJ Qbsr.
Import SourceSemantics.
Import Qckt Qb2J QbQF Qb2K QcwH.
Import QcwI Qa6P QcOw Qah Qej QaL.
Import Qaz.
Theorem builder_withdrawal_key_order input ctxt s0 k block site caller args pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
has_word caller(strlit "pl")pl0 ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs /\ w2n bs+80<=w2n arr0 /\w2n(block_key_address bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(lreach_reached _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ To Edge) Inside)as Rest.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key)
by(exact(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En) Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before initial (pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(returning_header_input_object input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia) SiFloor);exact SiValue. }
assert(SiBefore:has_word before(strlit "si")si).
{ unfold has_word in *;rewrite(execution_caller_input_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(execute_input_local before block si (path_code _ _ (proj1 M) _ _ A) Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(builder_payload_local block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold has_word in L,Local;rewrite L in Local;injection Local as <-.
rewrite Ptr,Addr in Published;injection Published as <-.
destruct(returned_withdrawals_after_block_key input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs & Record & Before & After).
exists bs;split;[|exact(conj Before After)].
destruct(reached_keeps_key _ _ (proj1 Qej.block_pointer_after_init) constructor_tail resumed _ before (path_code _ _ (proj1 M) _ _ Resume) eq_refl To)as(_ & Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End QcwJ.
