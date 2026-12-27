From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0046 ProofBatch0042 ProofBatch0026 ProofBatch0038 ProofBatch0022 ProofBatch0058 ProofBatch0019 ProofBatch0052 ProofBatch0005 ProofBatch0004 ProofBatch0024 ProofBatch0047 ProofBatch0023 ProofBatch0037 ProofBatch0035 ProofBatch0059 ProofBatch0060 ProofBatch0013 ProofBatch0009 ProofBatch0006 ProofBatch0012 ProofBatch0034 ProofBatch0030 ProofBatch0015 ProofBatch0053 ProofBatch0028 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0003 ProofBatch0031 ProofBatch0011 ProofBatch0001 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0036 ProofBatch0016 ProofBatch0044 ProofBatch0045 ProofBatch0051 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0039 ProofBatch0043 ProofBatch0054 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0041 ProofBatch0048 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaLT.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qay Qbb QbA QaV.
Import words.
Import Qch Qdx Qce.
Import Qbh QbF Qbr QaV.
Import Qga Qdy Qai QiQ Qih Qal4 Qax Qae QQ QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc QiC QgZ Qti Qfu Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QL7 QY QZ Qah QaI QaC Qaj Qba.
Definition vector_offset (receipt:bool):N:=if receipt then 72 else 40.
Definition publish_block_vector receipt:=Store(gas_addr(strlit "bo")(vector_offset receipt))(Var Local(block_list_key receipt)).
Definition first_list_command(p:prog 64):=match p with DecCall _ _ _ _ (Seq w _) => Some w |_=>None end.
Example vector_publication_syntax:forall receipt,
map first_list_command(guest_sites(block_list_mark receipt)QG.entry_call)=[Some(publish_block_vector receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,
let mark:=block_list_mark receipt in
let site:=DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail in
forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output QG.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qce.writer_family)(functions guestAst)=true /\
excludes_site mark Qce.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true.
Proof. intros [] tail;vm_compute;repeat split;reflexivity. Qed.
Definition vector_return_tail(p:prog 64):=match p with DecCall _ _ _ _ (Seq _ q)=>Some q|_=>None end.
Definition vector_continuation receipt:=match guest_sites(block_list_mark receipt)QG.entry_call with
|p::_=>match vector_return_tail p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map vector_return_tail(guest_sites(block_list_mark receipt)QG.entry_call)=[Some(vector_continuation receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque vector_continuation guestAst guest_table message_wrapper guest_sites.
Import QaN.
Theorem funded_published_vector_canonical {F} receipt (start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start message_wrapper en ->lower<=clock en ->
exists rest t bo l data hp,rest=vector_continuation receipt /\
reached QG.entry_call start rest t /\reached rest t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n data+128)(globals t) /\
gas_cell t bo(vector_offset receipt)=panSem.Word l /\vector_words t l data 0 16 /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\data=heap_next l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(initial_block_list_before_message receipt start en lower M Base Prior Saved Visit Time)
as(tail & s & ret & l & data & hp & Seen & Run & Ptr & Root & Words & Header & Room & Heap & Path).
set(caller:=set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret))in *.
assert(Ts:lower<=clock s).
{ pose proof(path_clock_bound _ _ _ _ Path)as P;change(clock en<=clock ret)in P;
pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(block_record_at_observer _ _ start s lower (vector_observer_checked receipt tail) M Base Prior Saved Seen Ts)
as(bo & h & Bo & H & Old).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
assert(C:=path_code _ _ (proj1 M) _ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));
rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (function_body guestFn_lst_new,initial_vector_entry s) C eq_refl _ _ Run);exact Bo. }
assert(Mark:block_list_mark receipt(DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail)=true)
by(destruct receipt;reflexivity).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member.
pose proof(in_map vector_return_tail _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map first_list_command)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn [first_list_command]in Eq;injection Eq as <-.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cc.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & t & Edge & Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
assert(No:excludes_site message_alloc_head Qce.writer_family(publish_block_vector receipt)=true)by(destruct receipt;reflexivity).
pose proof(excluded_reach _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(stored_word caller t (gas_addr(strlit "bo")(vector_offset receipt))(Var Local(block_list_key receipt))
_ l (gas_address_eval _ _ _ _ Bc)(bind_same _ _ _) H4)as(_ & Cell & Keep).
assert(Canonical:data=heap_next l(n2w 24)).
{ destruct(heap_list_vector_header (initial_vector_entry s) ret l (ValWord l) C Ptr (proj2 Old) Run)as(cap & _ & _ & _ & W & _).
destruct Words as(W0 & _);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(store_keeps_bindings _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:allocated_through(w2n data+128)(globals ret)).
{ destruct(heap_list_vector_storage (initial_vector_entry s) ret l (ValWord l) C Ptr (proj2 Old) Run)
as(esz & cap & Esz & Cap & Next & Space & _ & _ & W & _).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-.
destruct Words as(W0 & _);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:vector_offset receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0 & W8 & W16);unfold vector_words,gas_cell in *.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;
rewrite !frame_slot_offset in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaLT.

Module Qaqd.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qay Qbb QbA QaV.
Import words.
Import Qch Qdx Qce.
Import Qbh QbF Qbr QaV.
Import Qga Qdy Qai QiQ Qih Qal4 Qax Qae QQ QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc QiC QgZ Qti Qfu Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QL7 QkI QwU Qcp QaC QY Qaj QaM QaB Qah Qba.
Import QCB QacN QaN QaG Qaa QaA QcD QZ QaI.
Local Opaque guestAst guest_table message_wrapper.
Definition after_output_factories:=checked_suffix "bal_init" output_tail.
Definition receipt_field_ready {F}(s:state 64 F) bo arr:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals s) /\
gas_cell s bo 32=panSem.Word arr.
Definition receipt_factory_route p:=forall F(s en:state 64 F) bo arr,
mapped s ->receipt_field_ready s bo arr ->reached p s message_wrapper en ->
exists t,reached p s after_output_factories t /\reached after_output_factories t message_wrapper en /\receipt_field_ready t bo arr.
Lemma receipt_route_end:receipt_factory_route after_output_factories.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma receipt_route_store off e q:32<off<88 ->receipt_factory_route q ->
receipt_factory_route(Seq(Store(gas_addr(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M (Bo & Floor & Cell) Path.
destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Yes).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 M)
(eq_refl:excludes_site message_alloc_head Qce.writer_family(Store(gas_addr(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(store_keeps_bindings _ _ _ _ W))as G;
pose proof(store_above s u (gas_addr(strlit "bo")off) e _ (w2n bo+off) M(gas_address_eval s _ _ _ Bo))as Keep;
pose proof(mapped_preserved _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h & H & Bounds);pose proof(w2n_lt h);lia).
assert(Ready:receipt_field_ready u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold gas_cell in *.
rewrite Keep;try assumption;rewrite frame_slot_offset by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t & A & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma receipt_route_factory k key sh args q:
heap_list_family(block_factory_name k)=true ->receipt_factory_route q ->
receipt_factory_route(DecCall key sh(block_factory_name k)args q).
Proof.
intros A Next F s en bo arr M (Bo & Floor & Cell) Path.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Ex _ _ _ _ _ _ (proj1 M) H A)as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);congruence.
- set(frame:=word_points_to(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite frame_slot_offset;[lia|destruct Floor as(h & _ & Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>
destruct(block_factory_frame k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' & Cell');
pose proof(mapped_preserved _ _ _ _ W M)as Mu;
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) H ltac:(destruct k;reflexivity))as Allowed;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (pr,st) (proj1 M) Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:receipt_field_ready caller bo arr)
by(split;[cbn [set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem receipt_array_crosses_factories:receipt_factory_route after_receipt_array.
Proof.
repeat first[apply receipt_route_end|apply receipt_route_store;[cbn;lia|]|
apply(receipt_route_factory BlockAllocate);[reflexivity|]|apply(receipt_route_factory BlockList);[reflexivity|]].
Qed.
Import QaLT.
Definition after_logs_binding:=match after_receipt_array with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem published_receipt_field_after_factories {F}(start t en:state 64 F) lower bo arr:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start after_receipt_array t ->reached after_receipt_array t message_wrapper en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->gas_cell t bo 32=panSem.Word arr ->
exists ready,reached QG.entry_call start after_output_factories ready /\reached after_output_factories ready message_wrapper en /\
receipt_field_ready ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(block_record_at_observer _ _ start t lower (vector_observer_checked false after_logs_binding)
M B Prior Saved Root ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia))as(b & hp & Name & Heap & Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mt)
(eq_refl:keeps_key(strlit "bo")outside_block_callers after_receipt_array=true) Path))as Same.
rewrite Same,Name in Bo;injection Bo as <-.
assert(Ready:receipt_field_ready t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(receipt_array_crosses_factories F t en b arr Mt Ready Path)as(z & At & Rest).
exists z;split;[eapply reached_trans;eassumption|exact Rest].
Qed.
End Qaqd.

Module QoI.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qay Qbb QbA QaV.
Import words.
Import Qch Qdx Qce.
Import Qbh QbF Qbr QaV.
Import Qga Qdy Qai QiQ Qih Qal4 Qax Qae QQ QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc QiC QgZ Qti Qfu Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QL7 QkI QwU Qcp QaC QY Qaj QaM QaB Qah Qba.
Import QCB QacN QaN QaG Qaa QaA QcD QZ QaI.
Local Opaque guestAst guest_table message_wrapper.
Import Qaqd QcU Qag Qau QaB Qi3.
Definition first_system_site:=checked_suffix "process_unchecked_system_transaction" after_output_factories.
Definition setup_builder_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:
after_output_factories=Seq setup_builder_call(Seq Skip first_system_site) /\
forallb(excluded_entry message_alloc_head builder_family)(functions guestAst)=true /\
excludes_site message_alloc_head builder_family setup_builder_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition funded_block_frame {F}(s:state 64 F)bo low frame:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\allocated_through low(globals s) /\holds frame(memory s).
Lemma receipt_global_factory {F} k key args (s t:state 64 F) bo low frame:
(forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->funded_block_frame s bo low frame ->
evaluate(panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args,s)=(None,t) ->funded_block_frame t bo low frame.
Proof.
intros Owned Nb Nh M (Bo & Floor & Cell) Exec;rewrite evaluate_eqn in Exec;cbn [evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(block_factory_name k)vs)as[[pc [ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as <-.
assert(C:QJ.entry_call s(block_factory_name k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(block_factory_frame k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp & Heap & Room) & Kept).
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) C ltac:(destruct k;reflexivity))as Ok.
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M) Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn [set_kvar set_global set_globals set_locals globals];
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition builder_fields_framed (p:prog 64):=forall F(s t:state 64 F)bo low frame ret,
(forall x,cells frame x ->w2n x+8<=low) ->mapped s ->funded_block_frame s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->funded_block_frame t bo low frame.
Lemma builder_field_step k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->builder_fields_framed q ->
builder_fields_framed(Seq(panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(returning_sequence (panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args) q s t ret eq_refl R)as(u & W & Tail).
exact(More F u t bo low frame ret Owned (mapped_preserved _ _ _ _ W M)(receipt_global_factory k key args s u bo low frame Owned Nb Nh M L W) Tail).
Qed.
Lemma builder_field_done:builder_fields_framed(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M (B & (hp & H & Room) & W)E.
destruct(returning_sequence (Assign Global(strlit "bal_index")(Const(n2w 0))) _ s t ret eq_refl E)as(u & Put & R).
rewrite evaluate_eqn in Put;cbn [evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as <-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _ <-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn [set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem builder_framed_prior:builder_fields_framed(function_body guestFn_bal_init).
Proof.
repeat first[apply builder_field_done|apply(builder_field_step BlockHashTable);[discriminate|discriminate|]|
apply(builder_field_step BlockAllocate);[discriminate|discriminate|]].
Qed.


Theorem prior_frame_at_first_system {F}(start z en:state 64 F) bo low frame:
(forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached QG.entry_call start after_output_factories z ->reached after_output_factories z message_wrapper en ->
funded_block_frame z bo low frame ->exists t,reached QG.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
funded_block_frame t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax & Ex & No).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 Mz) No Tail);congruence. }
match goal with W:evaluate(setup_builder_call,_)=(None,?st) |- _=>pose proof(mapped_preserved _ _ _ _ W Mz)as Mt;
assert(Rt:funded_block_frame st bo low frame)end.
{ match goal with W:evaluate(setup_builder_call,_)=(None,_)|-_=>destruct(ordinary_call_exit _ _ _ _ _ W Logic.I)
as(vs & pc & ls & rt & rv & mid & _ & L & Run & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(builder_framed_prior F (set_locals ls(dec_clock z)) mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached QG.entry_call start (Seq Skip first_system_site)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(reach_first _ _ _ _ Tail)as[(E & _)|(q & u & Step & Last)].
{ pose proof(f_equal message_alloc_head E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 Mt)(eq_refl:excludes_site message_alloc_head builder_family Skip=true) Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as <- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem receipt_field_at_first_system {F}(start z en:state 64 F) bo arr:
mapped start ->reached QG.entry_call start after_output_factories z ->reached after_output_factories z message_wrapper en ->
receipt_field_ready z bo arr ->exists t,reached QG.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
receipt_field_ready t bo arr.
Proof.
intros M R Path Ready;apply(prior_frame_at_first_system start z en bo (w2n bo+88)(word_points_to(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_ & (h & _ & S) & _);rewrite frame_slot_offset;pose proof(w2n_lt h);lia.
Qed.
End QoI.

Module QFK.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Section UniqueSite.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Definition children_safe(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>off a && off b
|While _ _=>false
|Dec _ _ _ b=>off b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f && off b
|Call _ f _=>outside f|_=>true end.
Definition single_choice(p:prog 64):bool:=match p with
|Seq a b=>off a ||off b
|While _ b=>off p
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>outside f ||off b
|_=>true end.
Definition separated(p:prog 64):bool:=if mark p then children_safe p else single_choice p.
Hypothesis closed:forallb(excluded_entry mark outside)(functions guestAst)=true.
Local Opaque guestAst guest_table evaluate.
Lemma no_marked_child {F} p (s:state 64 F) q t:code s=guest_table ->children_safe p=true ->child_run p s q t ->off q=true.
Proof.
intros C Q H;destruct H;cbn[children_safe]in Q.
- exact Q.
- exact(proj1(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- apply andb_true_iff in Q as[A B];destruct(negb _);assumption.
- apply(excluded_body mark outside closed _ _ _ _ _ _ C H);destruct kind as[[dst [[tag [k h]]|]]|];cbn[children_safe]in Q;try exact Q;exact(proj1(proj1(andb_true_iff _ _)Q)).
- apply(excluded_body mark outside closed _ _ _ _ _ _ C H);exact(proj1(proj1(andb_true_iff _ _)Q)).
- discriminate Q.
- discriminate Q.
- exact(proj2(proj1(andb_true_iff _ _)Q)).
- exact(proj2(proj1(andb_true_iff _ _)Q)).
Qed.
Lemma call_child_deterministic {F}(s:state 64 F) f args a x rt b y sh:
QJ.entry_call s f args a x rt ->QJ.entry_call s f args b y sh ->a=b /\ x=y.
Proof. intros(v & V & L & _)(w & W & R & _);rewrite V in W;injection W as <-;rewrite L in R;now injection R. Qed.
Lemma live_child_unique {F} p(s:state 64 F)q t r u:
code s=guest_table ->single_choice p=true ->child_run p s q t ->child_run p s r u ->off q=false ->off r=false ->q=r /\t=u.
Proof.
intros C Safe A B;destruct A;inversion B;subst;cbn[single_choice]in Safe;intros Q R;
try solve[split;congruence|apply orb_true_iff in Safe;intuition congruence].
all:try match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
first [constr_eq E G;fail 1|destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst] end.
all:try solve[split;congruence].
all:try solve[apply orb_true_iff in Safe as[Name|Suffix];[match goal with E:QJ.entry_call _ _ _ ?b _ _,No:off ?b=false |- _=>pose proof(excluded_body mark outside closed _ _ _ _ _ _ C E Name);congruence end|congruence]].
1: rewrite H in H6;injection H6 as <-;split;reflexivity.
all:apply orb_true_iff in Safe as[Name|Suffix];try congruence.
all:match goal with E:QJ.entry_call _ _ _ ?b _ _,N:off ?b=false |- _=>assert(X:off b=true)by(eapply excluded_body;[exact closed|exact C|exact E|exact Name]);congruence end.
Qed.
End UniqueSite.
End QFK.

Module QJK.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFK QaV.
Import QG Qc4 Qb1 Qbr.
Definition beacon_site_mark(p:prog 64):=match p with
| Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Definition outside_beacon:=outside_names(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"]).
Example beacon_unique_check:
forallb(excluded_entry beacon_site_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated beacon_site_mark outside_beacon p)) QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
End QJK.

Module QaY5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe8 QnX Qiy QiC QlR Qtt QlA Qih QbP QnS.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Import Qaf Qbf QbM.
Import QsZ Qai Qsl QbN.
Import Qdy Qfb Qdk Qao Qkp.
Import Qad QbF QkI Qb4 Qal4 Qab Qa0 Qbq QwU QaC QaI QU Qaj QaW QY Qcy QgO.
Import QFi.
Import QoI Qaqd QJK QacN QaG QaN QcD Qdz Qbu Qah Qga Qba QaZ QZ QcI.
Definition into_first_system(p:prog 64):=forall F(s first:state 64 F) bo frame,
mapped s ->(forall a,cells frame a ->w2n a+8<=w2n bo+32) ->funded_block_frame s bo (w2n bo+88) frame ->
caller_path beacon_site_mark first_system_site first p s ->funded_block_frame first bo (w2n bo+88) frame.
Lemma stopped_caller_state {F} mark target(t:state 64 F) p s:caller_path mark target t p s ->mark p=true ->s=t.
Proof. intro Path;destruct Path;congruence. Qed.
Lemma first_system_stops:into_first_system first_system_site.
Proof. intros F s first bo fr M Own Start Path;rewrite <-(stopped_caller_state _ _ _ _ _ Path eq_refl);exact Start. Qed.
Lemma first_system_seq a b:beacon_site_mark(Seq a b)=false ->
(forall F(s t:state 64 F) bo frame,mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->
funded_block_frame s bo(w2n bo+88)frame ->evaluate(a,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)frame) ->
into_first_system b ->into_first_system(Seq a b).
Proof.
intros Off Safe Rest F s first bo fr M Own Live Path;inversion Path;subst;try congruence.
eapply Rest;[eapply mapped_preserved;eassumption|exact Own|eapply Safe;eassumption|eassumption].
Qed.
Lemma factory_prior_store off e:32<=off<88 ->forall F(s t:state 64 F) bo frame,
mapped s ->(forall x,cells frame x ->w2n x+8<=w2n bo+32) ->funded_block_frame s bo(w2n bo+88)frame ->
evaluate(panLang.Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)frame.
Proof.
intros Offset F s t bo fr M Own (Bo & Floor & Held) Run;pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]].
assert(Room:w2n bo+88<dimword 64)by(destruct Floor as(h & _ & Gap);pose proof(w2n_lt h);lia).
apply(holds_local fr (memory s) (memory t));[|exact Held].
intros x X;apply(store_above s t (gas_addr(strlit "bo")off) e (bo+n2w off)%w (w2n bo+32) M (gas_address_eval s _ _ _ Bo));[rewrite frame_slot_offset by lia;lia|exact Run|pose proof(Own x X);lia].
Qed.
Lemma first_system_factory k n sh args b:into_first_system b ->into_first_system(DecCall n sh(block_factory_name k)args b).
Proof.
intros Next F s first bo fr M Own (Bo & Floor & Held) Way;inversion Way;subst;try discriminate.
lazymatch goal with Call:QJ.entry_call s _ _ ?pc ?ls ?rt,E:evaluate(?p,?en)=(Some(panSem.Return ?rv),?mid),W:caller_path _ _ _ b ?bound |- _=>
destruct(block_factory_frame k s mid _ _ _ _ _ _ fr M Call Floor ltac:(intros x X;pose proof(Own x X);lia) Held E)as(Floor' & Held');
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) Call ltac:(destruct k;reflexivity))as Allowed;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (p,en) (proj1 M) Allowed _ _ E)as G;
apply(Next F bound first bo fr (mapped_preserved _ en _ _ E M) Own);[split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));now rewrite G|exact(conj Floor' Held')]|exact W]end.
Qed.
Lemma builder_keeps_prior:forall F(s t:state 64 F) bo fr,mapped s ->(forall a,cells fr a ->w2n a+8<=w2n bo+32) ->
funded_block_frame s bo(w2n bo+88)fr -> evaluate(setup_builder_call,s)=(None,t) ->funded_block_frame t bo(w2n bo+88)fr.
Proof.
intros F s t bo fr M Own Live Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & _ & L & E & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(builder_framed_prior F (set_locals ls(dec_clock s)) mid bo (w2n bo+88) fr rv ltac:(intros x X;pose proof(Own x X);lia) M Live E).
Qed.
Theorem transaction_array_to_first:into_first_system receipt_alloc.
Proof.
repeat first[apply first_system_stops|apply(first_system_factory BlockAllocate)|apply(first_system_factory BlockList)|
apply first_system_seq;[reflexivity|first[apply factory_prior_store;cbn;lia|exact builder_keeps_prior|intros F s t bo fr M Own Live Run;rewrite evaluate_eqn in Run;injection Run as <-;exact Live]|]].
Qed.
Import Qa5y QbJ.
Definition array_to_beacon:=spine_route beacon_site_mark receipt_alloc.
Example array_to_beacon_checked:unique_route array_to_beacon beacon_site_mark receipt_alloc first_system_site /\
spine_check array_to_beacon beacon_site_mark beacon_site_mark receipt_alloc=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem first_system_transaction_array {F}(start first:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start first_system_site first ->lower<=clock first ->
exists bo array,FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\memaddrs first(bo+n2w 24)%w /\
gas_cell first bo 24=panSem.Word array /\w2n bo+88<=w2n array<=w2n heap_limit /\array=heap_next bo(n2w 88).
Proof.
intros M B U P At Cut;destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start first Route (proj1 M) At)as(pub & Pub & Path).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(route_reaches _ _ _ _ _ Path)as R.
pose proof(path_clock_bound _ _ _ _ R)as Time.
destruct(timed_transaction_array_publication start pub lower M B U P Pub ltac:(lia))
as(bo & arr & n & hp & _ & G & D & Slot & Gap & Fit & H & Hi & Exact).
set(fr:=word_points_to(bo+n2w 24)%w(panSem.Word arr)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n bo+32)by(intros a ->;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
assert(Ready:funded_block_frame pub bo(w2n bo+88)fr).
{ split;[exact G|split;[exists hp;split;[exact H|lia]|exact Slot]]. }
destruct(transaction_array_to_first F pub first bo fr Mp Own Ready (lexical_prefix _ _ _ _ _ pub first Route Scan (proj1 Mp) Path))as(Bo & Floor & Cell).
exists bo,arr;split;[exact Bo|split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mp);exact D|split;[exact Cell|split;[lia|exact Exact]]]].
Qed.
End QaY5.

Module QLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qab Qap QbN Qbc Qga Qah QZ Qkp QaG.
Local Definition pending_publication(p:prog 64):=match p with
|Seq (Store _ (Var Local k)) _=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:sole_parent pending_publication receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem pending_descriptor_publication input ctxt s0 k rows tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start receipt_tail rows ->
has_word rows(strlit "txs")tx ->has_word rows(strlit "rcs")rc ->
exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w /\
gas_cell rows bo 24=Word tx /\w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_sole_parent _ _ _ _ _ unique_publication_parent (proj1 M) At eq_refl)as(u & Pub & Edge).
destruct(reached_array_publication_locals start u M Base Sites Pub)
as(bo & arr & w & top & (init & Seen & Heap) & A & _ & Bo & Dom & Slot & Gap & _).
destruct(output_record_permanent_floor start init output_init M Base eq_refl Seen)as(ptr & Hp & Low & _).
unfold heap_ptr_at in Heap;rewrite Heap in Hp;injection Hp as <-.
assert(C:code u=guest_table)by exact(path_code _ _ (proj1 M) _ _ Pub).
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;discriminate Look.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
destruct(count_bytes_read u vs Args)as(n & N & ->).
destruct(entry_locals u _ _ _ _ _ _ _ _ _ C alloc_lookup_fields (ex_intro _ _ (conj Args(conj Look Tick))) Args)as(Sh & Ls).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return en z (array_bytes n) rv C ltac:(subst;reflexivity) E)
as(old & Hp & Space & Cap & -> & Mem & G)end.
unfold has_word in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as <-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold gas_cell in *;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End QLC.

Module Qbrx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import QY Qe6 Qqx Qaj Qkc QaC QaI QU Qcy Qo3 QwE QLX Qgu QLZ Qat QZ.
Open Scope N_scope.
Local Opaque evaluate.
Definition output_descriptor_address off high:exp 64:=Op asm.Add
([gas_load(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then [panLang.Const(n2w 8)]else [])).
Definition output_descriptor_store off key high:prog 64:=Store(output_descriptor_address off high)
(RField(if high:bool then 1 else 0)(Var Local key)).





Lemma output_descriptor_address_eval {F}(s:state 64 F) bo arr idx off high:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=panSem.Word arr ->has_word s(strlit "index")idx ->
eval s(output_descriptor_address off high)=Some(ValWord(if high then (slice_address arr idx+n2w 8)%w else slice_address arr idx)).
Proof.
intros B D W I;pose proof(read_stored_scalar s (gas_addr(strlit "bo")off) _ _ (gas_address_eval _ _ _ _ B) D W)as R.
change(eval s(gas_load(strlit "bo")off)=Some(ValWord arr))in R.
unfold output_descriptor_address;remember(gas_load(strlit "bo")off)as e in *.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Theorem execution_descriptor_stores {F}(s u t:state 64 F) bo arr idx off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=panSem.Word arr ->has_word s(strlit "index")idx ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr idx ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
let dst:=slice_address arr idx in memory t dst=Word ptr /\memory t(dst+n2w 8)%w=Word len /\
forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (output_descriptor_address_eval s bo arr idx off false B D W I) V First)as(_ & Ptr & Kept).
destruct(store_keeps_bindings _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:gas_cell u bo off=Word arr)by(unfold gas_cell;rewrite Kept by exact Sep;exact W).
assert(Iu:has_word u(strlit "index")idx)by(unfold has_word;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (output_descriptor_address_eval u bo arr idx off true Bu Du Wu Iu) Vu Second)as(_ & Len & Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End Qbrx.

Module QbFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Theorem append_execution_descriptor {F}(s u t:state 64 F) bo arr h i off key ptr len frame:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=Word arr ->has_word s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr(n2w i) ->
w2n arr+16*(i+1)<=w2n h ->indexed_value_range h ptr len ->len<>n2w 0 ->
indexed_descriptor_values s arr h i ->holds frame(memory s) ->
disjoint_cells(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=tx_length_cell arr i) ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
indexed_descriptor_values t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(execution_descriptor_stores s u t bo arr (n2w i) off key ptr len Bo D W Ix Value Away First Second)
as(Ptr & Len & Other).
destruct(descriptor_offset arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(descriptor_prefix_append s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(heap_frame frame _ (memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End QbFY.

Module QM6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Import QbFY QZ.
Lemma prefix_cell_range arr h n a:cells(descriptor_prefix_assertion arr h n)a ->
w2n arr+16*n<=w2n h ->w2n arr<=w2n a /\w2n a+8<=w2n arr+16*n.
Proof.
intros (j & J & [->| ->]) Fit.
- rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma store_disjoint_prefix src other h i k:
w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h ->
(w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->
disjoint_cells(cells(descriptor_prefix_assertion other h k))(fun a=>a=(src+n2w(16*i))%w \/a=tx_length_cell src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(prefix_cell_range _ _ _ _ Cell Other)as Old.
assert(New:cells(descriptor_prefix_assertion src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(prefix_cell_range _ _ _ _ New Fit);lia.
Qed.
Theorem append_with_companion_array {F}(s u t:state 64 F) bo arr other mark i k off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=Word arr ->has_word s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr(n2w i) ->
w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark ->
(w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->
indexed_value_range mark ptr len ->len<>n2w 0 ->
indexed_descriptor_values s arr mark i ->indexed_descriptor_values s other mark k ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
indexed_descriptor_values t arr mark(i+1) /\indexed_descriptor_values t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(append_execution_descriptor s u t bo arr mark i off key ptr len (descriptor_prefix_assertion other mark k)
Bo Slot Array Ix Value Away Fit Range Nz Prefix Other (store_disjoint_prefix arr other mark i k Fit Room Order) First Second).
Qed.
End QM6.

Module QbKA.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import Qb7U QaJa QNW Qmb QeB QchV QQ Qad QbV Qap QbU QZ Qae Qax QT.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma descriptor_length (n:N):1<=n<=heapEnd ->
w2n(n2w n:word 64)=n /\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem returned_transaction_descriptor {F}(s t:state 64 F) hp fp sp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sponge_frontier<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n heap_limit ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\indexed_value_range mark ptr len /\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(wrapper_encoding_result s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n sponge_frontier)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr & n & Bound & Size & ->);destruct(descriptor_length n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply heap_buffer_indexed_value;lia|exact Nz]].
Qed.
Theorem returned_receipt_descriptor {F}(s t:state 64 F) hp st pad front mark ret:
mapped s ->heap_ptr_at s hp ->keccak_scratch_layout s st pad front ->
w2n sponge_frontier<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n heap_limit ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\indexed_value_range mark ptr len /\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(encoded_receipt_result s t hp st pad front ret M H ltac:(lia) S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n sponge_frontier)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr & n & Dest & Size & ->);destruct(descriptor_length n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply heap_buffer_indexed_value;lia|exact Nz]].
Qed.
End QbKA.

Module QbPn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qgb QaM.
Import extra.
Import QaL QJ.
Local Opaque evaluate.
Lemma returning_pair_store_site {F} k sh f args p q tail (s t:state 64 F)ret vs pc ls rt val z mid after:
let binding:=DecCall k sh f args (Seq p(Seq q tail)) in let bound:=set_var k val(set_locals(locals s)z)in
evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root binding s) Run)
as(vals & pc' & ls' & rt' & val' & z' & last & A' & L' & _ & Body' & At & _).
rewrite A in A';injection A' as <-;rewrite L in L';injection L' as <- <- <-;rewrite Body in Body';injection Body' as <- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End QbPn.

Module QcMo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Import QM6 QbFY QbKA Qmb Qkp Qo3 QJ QQ QN Qao QaA Qat QLU QZ Qax Qae Qad Qap Qak QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import QbPn.
Import QaI.
Theorem transaction_encoding_appends_at_site {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word tx ->has_word s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n heap_limit ->
output_descriptor_prefixes s tx rc mark i ->evaluate(from_encoding,s)=(Some(panSem.Return ret),t) ->
exists (v finish:state 64 F),reached from_encoding s descriptor_tail v /\has_word v(strlit "index")(n2w i) /\evaluate(descriptor_tail,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
indexed_descriptor_values v tx mark(i+1) /\indexed_descriptor_values v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap [Tx Rc] Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_transaction")=Some([(strlit "tx",One)],(function_body guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(returned_transaction_descriptor en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
destruct(proj2(wrapper_encoding_result en z hp fp sp _ M A O Wrap))as(next & P & Ord & Grow & Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->indexed_descriptor_values s arr mark i ->indexed_descriptor_values u arr mark i).
{ intros arr Bound H;apply(holds_local(descriptor_prefix_assertion arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(prefix_cell_range arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(encoding_keeps_block_pointer en z _ (proj1 M) Wrap);exact Bo).
assert(SlotU:gas_cell u bo 24=Word tx).
{ unfold gas_cell;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (descriptor_write false) _ u finish ret eq_refl End)as(mid & First & Rest).
destruct(returning_sequence (descriptor_write true) _ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 24)%w<>slice_address tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(descriptor_offset tx i 8)),!frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply returning_pair_store_site;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Second)),(proj1(store_keeps_bindings _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(append_with_companion_array u mid v bo tx rc mark i i 24 (strlit "enc") ptr len BoU Du SlotU Iu Enc Away ltac:(lia) ltac:(lia) (or_introl Order) Range Nz (Old tx ltac:(lia) Tx) (Old rc Fit Rc) First Second).
Qed.
End QcMo.

Module QdbC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Import QM6 QbFY QbKA Qmb Qkp Qo3 QJ QQ QN Qao QaA Qat QLU QZ Qax Qae Qad Qap Qak QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import QbPn.
Import QcMo Qk0 Qab Qaa Qaf.
Theorem process_transaction_first_append {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word tx ->has_word s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n mark<=w2n heap_limit ->
(forall enc next,reached tx_body s from_encoding enc ->heap_ptr_at enc next ->w2n next+17<=w2n mark) ->
output_descriptor_prefixes s tx rc mark i ->evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists (v finish:state 64 F),reached tx_body s descriptor_tail v /\has_word v(strlit "index")(n2w i) /\evaluate(descriptor_tail,v)=(Some(panSem.Return ret),finish) /\
memory t=memory finish /\indexed_descriptor_values v tx mark(i+1) /\indexed_descriptor_values v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room [T R] Run.
destruct(transaction_encoding_frame s t ret M Run)as(enc & Site & Whole & Loc & Gb & Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next & P & Ord & Grow & Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:gas_cell enc bo 24=Word tx)by(unfold gas_cell;rewrite Same;exact Slot).
assert(IndexE:has_word enc(strlit "index")(n2w i))by(unfold has_word;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp -> indexed_descriptor_values s arr mark i ->indexed_descriptor_values enc arr mark i).
{ intros arr Span Init;apply(holds_local(descriptor_prefix_assertion arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(prefix_cell_range arr mark i a Owned ltac:(specialize(Room enc next Site (proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_ & _ & _ & _ & Ecell);exact Ecell. }
destruct(transaction_encoding_appends_at_site enc t ret bo tx rc mark next fp sp i Me P Ord (eq_trans Gb Bo) DomE SlotE IndexE BoLow Order ltac:(lia) ltac:(lia) (Room enc next Site (proj1 P)) Cap (conj(Keep tx ltac:(lia) T)(Keep rc Fit R)) Whole)
as(v & finish & At & IndexV & Tail & End & Pair).
exists v,finish;exact(conj(reached_trans _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End QdbC.

Module Que.
Import Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Import QM6 QbFY QbKA Qmb Qkp Qo3 QJ QQ QN Qao QaA Qat QLU QZ Qax Qae Qad Qap Qak QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import QNW QbU ProtectedGlobal QaW Qa5 QaL.
Definition receipt_encoding_binding:=match find_binding(strlit "rc")message_continuation with Some p=>p|_=>Skip end.
Definition receipt_encoding_suffix:=match receipt_encoding_binding with DecCall _ _ _ _ (Seq _ (Seq _ tl))=>tl|_=>Skip end.
Local Lemma receipt_keeps_bo {F}:@global_frame (strlit "bo") F (function_body guestFn_encode_receipt).
Proof. apply(full_globals_sound _ _ (preserves_key_sound _ 16));vm_compute;reflexivity. Qed.
Import QbPn.
Theorem receipt_encoding_appends_at_site {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:
mapped s ->heap_ptr_at s hp ->keccak_scratch_layout s st pad front ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->
gas_cell s bo 32=Word rc ->has_word s(strlit "index")(n2w i) ->
w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n heap_limit ->
indexed_descriptor_values s tx mark(i+1) ->indexed_descriptor_values s rc mark i ->
evaluate(receipt_encoding_binding,s)=(Some(panSem.Return ret),t) ->
exists(v finish:state 64 F),reached receipt_encoding_binding s receipt_encoding_suffix v /\evaluate(receipt_encoding_suffix,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
output_descriptor_prefixes v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(returned_receipt_descriptor en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
pose proof(encoded_receipt_frame en z hp st pad front _ M A ltac:(lia) O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->indexed_descriptor_values s arr mark k ->indexed_descriptor_values u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(descriptor_prefix_assertion arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(prefix_cell_range arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(receipt_keeps_bo en z _ (proj1 M) Wrap);exact Bo).
assert(SlotU:gas_cell u bo 32=Word rc).
{ unfold gas_cell;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (output_descriptor_store 32(strlit "rc")false) _ u finish ret eq_refl End)as(mid & First & Rest).
destruct(returning_sequence (output_descriptor_store 32(strlit "rc")true) _ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 32)%w<>slice_address rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(descriptor_offset rc i 8)),!frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply returning_pair_store_site;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(append_with_companion_array u mid v bo rc tx mark i (i+1) 32 (strlit "rc") ptr len BoU Du SlotU Iu Enc Away ltac:(lia) ltac:(lia) (or_intror Order) Range Nz (Old rc i ltac:(lia) ltac:(lia) Rc) (Old tx (i+1) ltac:(lia) ltac:(lia) Tx) First Second)as(R & T);exact(conj T R).
Qed.
End Que.

Module QNv.
Import Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Import QM6 QbFY QbKA Qmb Qkp Qo3 QJ QQ QN Qao QaA Qat QLU QZ Qax Qae Qad Qap Qak QT.
Import panLang.
Import panProps.
Import Ast.
Import Que QaL QkI Qem Qag.
Example receipt_after_transaction_stores:
prefix_target(bind_key(strlit "rc"))[strlit "index"]descriptor_tail=Some receipt_encoding_binding.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_receipt_after_transaction {F}(s t:state 64 F)ret:
evaluate(descriptor_tail,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail s /\
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\
evaluate(receipt_encoding_binding,u)=(Some(panSem.Return ret),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros Run;destruct(checked_prefix_path _ _ _ _ receipt_after_transaction_stores descriptor_tail s s t ret (reached_root _ _) Run)
as(u & last & Cut & At & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Cut _ _ End)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End QNv.

Module QNo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbrx QLG QeB Qd5 QeV Qqx QU Qe6 QY QaG.
Open Scope N_scope.
Local Opaque evaluate.
Import QM6 QbFY QbKA Qmb Qkp Qo3 QJ QQ QN Qao QaA Qat QLU QZ Qax Qae Qad Qap Qak QT.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import QbPn.
Import QcMo Qk0 Qab Qaa Qaf.
Import QdbC QNv Que QaL QkI Qub Qan Qa9 QbU.
Definition process_output_layout {F}(s:state 64 F) tx rc (mark:word 64) i:=exists bo hp fp sp,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\
memaddrs s(bo+n2w 24)%w /\gas_cell s bo 24=Word tx /\w2n bo+88<=w2n tx /\
w2n tx+16*(i+1)<=w2n rc /\w2n rc+16*i<=w2n hp /\w2n sponge_frontier<=w2n hp /\w2n mark<=w2n heap_limit /\
(forall enc next,reached tx_body s from_encoding enc ->heap_ptr_at enc next ->w2n next+17<=w2n mark) /\
(forall u,reached tx_body s receipt_encoding_binding u ->exists heap st pad front,
heap_ptr_at u heap /\keccak_scratch_layout u st pad front /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 32)%w /\gas_cell u bo 32=Word rc /\w2n front<=w2n bo /\w2n rc+16*(i+1)<=w2n heap /\
w2n sponge_frontier<=w2n heap /\w2n heap+9<=w2n mark).
Definition process_output_preservation {F}(s:state 64 F) tx rc mark i:=
(forall v u,reached tx_body s descriptor_tail v ->caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail v ->
indexed_descriptor_values v tx mark(i+1) ->indexed_descriptor_values v rc mark i ->
indexed_descriptor_values u tx mark(i+1) /\indexed_descriptor_values u rc mark i) /\
(forall v finish ret,reached tx_body s receipt_encoding_suffix v ->
evaluate(receipt_encoding_suffix,v)=(Some(panSem.Return ret),finish) ->
output_descriptor_prefixes v tx rc mark(i+1) ->output_descriptor_prefixes finish tx rc mark(i+1)).
Theorem process_transaction_appends_outputs {F}(s t:state 64 F)ret tx rc mark i:
mapped s ->has_word s(strlit "index")(n2w i) ->process_output_layout s tx rc mark i ->
process_output_preservation s tx rc mark i ->output_descriptor_prefixes s tx rc mark i ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->output_descriptor_prefixes t tx rc mark(i+1).
Proof.
intros M Index (bo & hp & fp & sp & A & O & Bo & Dom & Slot & BL & Order & Fit & Front & Cap & Room & Layout) [Middle Suffix] Initial Run.
destruct(process_transaction_first_append s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)
as(v & end1 & At & Iv & Tail & Mt & Tx & Rc).
destruct(returning_receipt_after_transaction v end1 ret Tail)as(u & last & Cut & Lu & Receipt & Ml & _).
assert(AtU:reached tx_body s receipt_encoding_binding u)by(eapply reached_trans;[exact At|apply lreach_reached;exact(caller_path_lexical _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap & st & pad & front & H & Scr & Bu & Du & SlotU & Floor & FitU & FrontU & RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu & Ru).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold has_word;rewrite Lu;exact Iv).
destruct(receipt_encoding_appends_at_site u last ret bo tx rc mark heap st pad front i (path_mapped _ _ _ _ M AtU) H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)
as(w & finish & Step & End & Mw & Pair).
pose proof(Suffix w finish ret (reached_trans _ _ _ _ _ _ AtU Step) End Pair)as Kept.
unfold output_descriptor_prefixes,indexed_descriptor_values in *;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End QNo.

Module Qawh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QbU Qjr.
Import QgV QdF.
Import Qwl QbF Qga Qbr QaV Qch Qdx Qce QaN Qdy Qai QiQ Qih Qal4 Qax Qae QQ Qah QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc.
Local Opaque guestAst guest_table message_wrapper.
 

Import Qor Qap Qie QbU Qaa.
Theorem output_descendant_sponge {F}(s u v:state 64 F) p q:mapped s ->base_addr s=n2w sourceBase ->
alloc_output_mark p=true ->reached QG.entry_call s p u ->reached p u q v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path Child;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(first & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge q v (Qaa.reached_trans _ _ _ _ _ _ T3 Child)).
Qed.
End Qawh.

Module QM7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ Qkp QaG.
Import Qb4 Qao QwU.
Import QSw Qax Qbrp QNo Que QiQ Qce Qcl Qdx Qawh Qch QaN Qbr QbU Qab.
Local Definition processor_heap_site(p:prog 64):=process_body_mark p || match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(excluded_entry processor_heap_site Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:
forallb(cut_entry alloc_output_mark process_body_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark process_body_mark before_block_output QG.entry_call=true /\
before_cut alloc_output_mark process_body_mark before_block_output tx_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_processor_geometry input ctxt s0 k rows en top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
(exists hp fp sp,arena_pointers en hp fp sp /\ordered_arenas hp fp sp /\w2n top<=w2n hp) /\
forall u,reached tx_body en receipt_encoding_binding u ->exists hp,heap_ptr_at u hp /\w2n top<=w2n hp<=w2n heap_limit /\
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Rows Within)as At.
assert(Floor:allocated_through(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached receipt_tail rows p u ->processor_heap_site p=true ->
exists hp,heap_ptr_at u hp /\w2n top<=w2n hp<=w2n heap_limit).
{ intros p u Site Mark;exact(observed_output_floor processor_heap_site receipt_tail rows u p (w2n top) outside_heap_writers
(path_code _ _ (proj1 M) _ _ Rows) ltac:(pose proof receipt_array_cuts;tauto) Floor Site Mark). }
split.
- destruct(transaction_entry_arenas start en M Base Sites At)as(hp & fp & sp & Ptr & Ord).
destruct(Heap _ _ Within eq_refl)as(h & H & Low & _).
pose proof(proj1 Ptr)as P;change(heap_ptr_at en hp)in P;unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(reached_trans _ _ _ _ _ _ Within Visit)eq_refl)as(hp & H & B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed & Root & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & s & Mark & Seen & Path).
exact(output_descendant_sponge start s u p receipt_encoding_binding M Base Mark Seen (reached_trans _ _ _ _ _ _ Path Visit)).
Qed.
End QM7.

Module QNP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ Qkp QaG.
Import QLC Qb4 Qao QwU.
Theorem descriptor_publication_before_processor input ctxt s0 k rows en tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start receipt_tail rows ->
has_word rows(strlit "txs")tx ->has_word rows(strlit "rcs")rc ->reached receipt_tail rows tx_body en ->
exists bo published,reached receipt_tail rows after_receipt_array published /\reached after_receipt_array published tx_body en /\
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w /\
memaddrs published(bo+n2w 32)%w /\gas_cell published bo 24=Word tx /\gas_cell published bo 32=Word rc /\
w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(pending_descriptor_publication input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo & Bo & Dom & Slot & Front & Gap).
pose proof receipt_array_cuts as(_ & _ & _ & _ & _ & _ & _ & Shape).
rewrite Shape in To.
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(q & t & Edge & Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Put)].
{ destruct(reach_first _ _ _ _ Way)as[(Bad & _)|(p & u & E & _)];[discriminate Bad|inversion E]. }
destruct(stored_word rows t _ (Var Local(strlit "rcs")) _ rc (gas_address_eval rows _ _ 32 Bo) Rc Put)as(Address & Written & Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold gas_cell in *;rewrite Other by exact Diff;auto.
Qed.
End QNP.

Module QNc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX Qay QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QNo Que QiQ Qab QNn QbU Qkp.
Definition published_slots_survive {F}(rows en:state 64 F) tx rc :=
forall bo published,reached receipt_tail rows after_receipt_array published ->reached after_receipt_array published tx_body en ->
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->
gas_cell published bo 24=Word tx ->gas_cell published bo 32=Word rc ->
gas_cell en bo 24=Word tx /\forall u,reached tx_body en receipt_encoding_binding u ->gas_cell u bo 32=Word rc.
Definition reached_encoder_room {F}(en:state 64 F)(mark:word 64):=
(forall u hp,reached tx_body en from_encoding u ->heap_ptr_at u hp ->w2n hp+17<=w2n mark) /\
(forall u hp,reached tx_body en receipt_encoding_binding u ->heap_ptr_at u hp ->w2n hp+9<=w2n mark).
Theorem process_layout_from_slot_frames input ctxt s0 k rows en caller site tx rc mark top n i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->lreach receipt_tail rows site caller ->
has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->i<n ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
w2n top<=w2n mark<=w2n heap_limit ->published_slots_survive rows en tx rc ->reached_encoder_room en mark ->
process_output_layout en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive [TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(lreach_lkeep k0 receipt_tail rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)ProofBatch0060.QNn.receipt_tail_slots k0 A). }
unfold has_word in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(descriptor_publication_before_processor input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)
as(bo & pub & Edge & To & Bo & D24 & D32 & T24 & T32 & Front & Left).
destruct(initialized_processor_geometry input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))
as((hp & fp & sp & P & O & High) & Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T & R).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached after_receipt_array pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers after_receipt_array=true)At));exact Bo. }
assert(Domain:forall p z,reached after_receipt_array pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h & H & B & Layout).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as A.
exists h,sponge_state_address,sponge_pad_address,sponge_frontier.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End QNc.

Module QbKB.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qab Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qb7 QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qfz QbF QgH Qb1.
Import Qgv QfQ.
Import QgI Qgw QdY QeQ.
Import Qgr Qac.
Import Qaz.
Import Qar Qcd Qd3 QdC Qe2 QaE.
Import QzK.

Import Qbd Qet Qb2 QeI QaH Qa2 QdF Qdl Qas Qc4 QcV QdN Qfb Qdk Qai QLB Qkq Qam QaX.
Import Qdr Qf9 Qgk QgD QgE Qa5y QaY5 QacN Qbn QCB QoI QJK QkI QFi QZ QaG QaN QwU Qao Qaf QaL Qaj Qa0 Qbq Qdz Qbu Qat Qad.
Import Qba.

Import QNc Que Qkp Qcg Qne Qjl Qbc.
Definition encoder_suffix (p:prog 64):=p=from_encoding \/ p=receipt_encoding_binding.
Theorem encoder_return_heap_floor {F}(s t:state 64 F)p hp ret:
encoder_suffix p ->code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n hp)(globals t).
Proof.
intros [->| ->] C H Cap Run;
lazymatch type of Run with evaluate(?q,_)=_=>refine(returning_marked_heap_floor q s t (w2n hp) ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End QbKB.

Module Q7P.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaL Qbq Qbm Qay QN QT QSU Qbc.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem binding_spine_unique {F} p (s u v:state 64 F) goal:checked_binding_spine p=true ->code s=guest_table ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply caller_mark_unique;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Q7P.

Module QadW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Import Qbm.
Import Qa0 Qaa.
Fixpoint route_root_checks (ds:list lexical_edge)(mark:prog 64->bool)(root:prog 64):bool:=match ds with
|[]=>true
|_::rest=>let tag:=path_mark rest mark in
negb(tag root) && excludes_site(disallowed_parent tag(immediate_mark tag))(fun _=>true)root && route_root_checks rest mark root end.
Theorem recover_relative_route {F} ds mark body goal root(start entry last:state 64 F):
unique_route ds mark body goal ->route_root_checks ds mark root=true ->code start=guest_table ->
reached QG.entry_call start root entry ->reached root entry goal last ->
exists s,reached root entry body s /\follows_route ds body s goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p U Checks C Base Reach.
- destruct U as[-> _];exists last;split;[exact Reach|split;reflexivity].
- cbn[unique_route]in U;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct U as[((Decl & Parents) & Only & _ & _) Tail].
cbn[route_root_checks]in Checks;apply andb_true_iff in Checks as[Q More];apply andb_true_iff in Q as[Off OK];apply Bool.negb_true_iff in Off.
destruct(IH b Tail More C Base Reach)as(u & At & Steps).
destruct(reached_incoming _ _ _ Decl Parents root entry u b (path_code _ _ C _ _ Base) OK Off At (unique_mark _ _ _ _ Tail))
as(a & s & V & Step & [Marked|(f & args & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected (immediate_mark(path_mark rest mark)) _ _ _ _ C (reached_trans _ _ _ _ _ _ Base V) Marked)as In;rewrite Only in In;destruct In as[<-|[]].
exists s;split;[exact V|exists b,u;auto].
Qed.
End QadW.

Module Qbdr.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qkp Qmb.
Definition transaction_encoding_mark(p:prog 64):=match p with DecCall k _ f _ (Seq(Store _ (RField 0(Var Local n))) _)=>bool_decide(k=strlit "enc") && bool_decide(f=strlit "encode_transaction") && bool_decide(n=strlit "enc")|_=>false end.
End Qbdr.

Module Q7h.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qab Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qb7 QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qfz QbF QgH Qb1.
Import Qgv QfQ.
Import QgI Qgw QdY QeQ.
Import Qgr Qac.
Import Qaz.
Import Qar Qcd Qd3 QdC Qe2 QaE.
Import QzK.

Import Qbd Qet Qb2 QeI QaH Qa2 QdF Qdl Qas Qc4 QcV QdN Qfb Qdk Qai QLB Qkq Qam QaX.
Import Qdr Qf9 Qgk QgD QgE Qa5y QaY5 QacN Qbn QCB QoI QJK QkI QFi QZ QaG QaN QwU Qao Qaf QaL Qaj Qa0 Qbq Qdz Qbu Qat Qad.
Import Qba.

Import QNc Que Qkp Qcg Qne Qjl Qbc.

Import QbKB Q7P QvU QLs QcI QadW Qbdr Qem.
Definition receipt_call_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then transaction_encoding_mark else receipt_call_mark.
Definition encoder_site(tx:bool):=if tx then from_encoding else receipt_encoding_binding.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=encoder_site tx in
forallb(excluded_entry mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine mark outside_transaction_entry tx_body=true /\mark site=true /\
prefix_target mark [] tx_body=Some site.
Proof. intros [];vm_compute;repeat split;reflexivity. Qed.
Theorem reached_encoder_exit {F}tx(s t u:state 64 F)ret:
code s=guest_table ->reached tx_body s (encoder_site tx) u ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists last,evaluate(encoder_site tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed & Scan & Name & Route).
destruct(checked_prefix_path _ _ _ _ Route tx_body s s t ret (reached_root _ _) Run)as(enc & last & Way & Visit & Slots & Eval).
destruct(caller_path_exit_memory _ _ _ _ _ Way _ _ Eval)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
pose proof(binding_spine_unique (encoder_mark tx)outside_transaction_entry Closed tx_body s u enc (encoder_site tx) Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.



Import QM7.
Definition processor_return_room {F}(last:state 64 F)(mark:word 64):=
forall endp,heap_ptr_at last endp ->w2n endp<=w2n heap_limit ->w2n endp+17<=w2n mark.
Theorem encoder_room_from_return input ctxt s0 k rows en last top mark ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->processor_return_room last mark ->reached_encoder_room en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rows En))as Me.
destruct(initialized_processor_geometry input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp & fp & sp & P & O & _) & Receipt).
assert(Bound:forall tx u next,reached tx_body en(encoder_site tx)u ->heap_ptr_at u next ->w2n next<=w2n heap_limit ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(reached_encoder_exit tx en last u ret (proj1 Me) Visit Run)as(z & Tail & Frame).
destruct(encoder_return_heap_floor u z (encoder_site tx)next ret ltac:(destruct tx;[left|right];reflexivity) (path_code _ _ (proj1 Me) _ _ Visit) Heap Limit Tail)
as(endp & Ptr & Grow & LimitEnd);rewrite <-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(transaction_encoding_frame en last ret Me Run)as(enc & Site & _ & _ & _ & Old).
destruct(encoder_spines true)as(Closed & Scan & Name & _).
pose proof(binding_spine_unique (encoder_mark true)outside_transaction_entry Closed tx_body en u enc from_encoding Scan (proj1 Me) Name Visit Site)as <-.
destruct(Old(n2w 0) hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low & _);unfold sourceBase in Low;lia))as(h & Q & Ord & _).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as <-.
exact(Bound true u next Visit Heap (proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h & P0 & (_ & Hi) & _);unfold heap_ptr_at in P0;rewrite Heap in P0;injection P0 as <-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End Q7h.

Module QciC.
Import QbQ.
Import Qaf.
Import Qcy.
Import extra.
Import Qcz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkp Qao Qau QaT Qax Qjb QH0 Qqx.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QUc QGE QSw Qb4 Qbs QkI Qa0 Qbm Qd0 QaP QbB QwU QdQ QkP.
Open Scope N_scope.
Import QnA QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqx Qae Qa0.
Import QaGG QJH Qch9 Qb0W QYG Qk0 QpE ProtectedGlobal QaW QaM QQ.
Import QaB Qb4 QaF QaO Qaa.
Import QbKz Qiv QKj.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
QJ.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Theorem indexed_iteration_states {F}(s t:state 64 F)i:
code s=guest_table ->has_word s(strlit "i")(n2w i) ->evaluate(tx_iteration,s)=(None,t) ->
exists d z en last val ret,reached tx_iteration s tx_decoder_body d /\
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached tx_iteration s tx_body en /\has_word en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(tx_body,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last /\globals d=globals s.
Proof.
intros C Ix Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & D & Cont & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in *;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in *.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter & Sh & Rt).
assert(Rd:reached tx_iteration s tx_decoder_body d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached tx_iteration s tx_cont c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(sequence_normal _ _ _ _ Cont)as(c0 & Sk & Tail);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(sequence_normal _ _ _ _ Tail)as(mid & RunCall & End).
assert(Site:reached tx_iteration s tx_call c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(ordinary_call_exit _ _ _ _ _ RunCall Logic.I)as(vals & p & binds & sh & ret & last & A & L & Body & _ & ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold has_word in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature c _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Rc) Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tick:clock c<>0)by(exact(returned_discard_has_clock _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:QJ.entry_call c(strlit "process_transaction")[loc "tx";loc "i"] tx_body ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick))) end.
assert(At:reached tx_iteration s tx_body en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:has_word en(strlit "index")(n2w i))by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(sequence_normal _ _ _ _ End)as(tmp & Sk & Inc);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(assignment_state _ _ _ _ Inc)as(advance & _ & ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.

Theorem descriptor_iteration_return_globals {F}(s t:state 64 F)i:
code s=guest_table ->has_word s(strlit "i")(n2w i) ->evaluate(tx_iteration,s)=(None,t) ->
exists d z en last val ret,reached tx_iteration s tx_decoder_body d /\
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) /\memory d=memory s /\
reached tx_iteration s tx_body en /\has_word en(strlit "index")(n2w i) /\memory en=memory z /\
evaluate(tx_body,en)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros C Index Run.
destruct(indexed_iteration_states s t i C Index Run)as(d & z & en & last & val & ret & Fields).
exists d,z,en,last,val,ret;tauto.
Qed.
End QciC.

Module QdbD.
Import Qad.
Import QaO QaF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb4 Qbs Qd0 QdQ QU QbB QN QT Qae Qcy.
Open Scope N_scope.
Import QWx QwU QJ Qd5.
Import QLU QbPm Q7h QaN Qaf QciC QkP Qaa Qao.
Theorem prefixes_with_return_room {F} root(start s t:state 64 F) ds js tx rc mark limit:
block_transactions s t ds js ->code start=guest_table ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,next) ->has_word head(strlit "i")(n2w i) ->
i<limit ->processor_return_room next mark ->output_descriptor_prefixes head tx rc mark i ->output_descriptor_prefixes next tx rc mark(i+1)) ->
forall i,i+N.of_nat(List.length ds)<=limit ->reached root start tx_loop s ->has_word s(strlit "i")(n2w i) ->
output_descriptor_prefixes s tx rc mark i ->output_descriptor_prefixes t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(loop_enters_children root start s u At H H0))as Next.
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock s)(n2w i) Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:processor_return_room u mark).
{ intros hp P0 Cap0.
assert(Floor:allocated_through (w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _ (trace_heap_floor _ _ _ _ _ Trace (path_code _ _ C _ _ Next) Floor));lia. }
specialize(IHTrace End (i+1) ltac:(lia) Next Stride (Step _ _ _ At H H0 Ix ltac:(lia) Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem arrays_with_return_room {F} root(start s t:state 64 F) tx rc mark n:
code start=guest_table ->reached root start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,next) ->has_word head(strlit "i")(n2w i) ->
i<n ->processor_return_room next mark ->output_descriptor_prefixes head tx rc mark i ->output_descriptor_prefixes next tx rc mark(i+1)) ->
output_descriptor_prefixes t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(source_work_total statement_steps tx_loop s)as(k & Work).
destruct(tx_loop_run s t _ k (path_code _ _ C _ _ At) Run Work)as(_ & Full);destruct(Full eq_refl)as(ds & js & Trace & _).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(trace_count_exact _ _ _ _ _ _ Trace Ix Num)as H.
change(signed_index(n2w 0))with 9223372036854775808 in H.
unfold signed_index in H;rewrite w2n_n2w in H.
change (dimword 64) with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite (N.mod_small n) in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(prefixes_with_return_room root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia) At Ix)as FullPrefix.
rewrite <-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F) tx rc h i:
memory t=memory s ->output_descriptor_prefixes s tx rc h i ->output_descriptor_prefixes t tx rc h i.
Proof. unfold output_descriptor_prefixes,indexed_descriptor_values;intros E;rewrite E;trivial. Qed.
Theorem bounded_arrays_with_return_room {F} root(start s t:state 64 F) tx rc mark n:
code start=guest_table ->reached root start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head d z v i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_decoder_body d ->
evaluate(tx_decoder_body,d)=(Some(panSem.Return v),z) ->output_descriptor_prefixes d tx rc mark i ->output_descriptor_prefixes z tx rc mark i) ->
(forall head en last ret i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->output_descriptor_prefixes en tx rc mark i ->output_descriptor_prefixes last tx rc mark(i+1)) ->
output_descriptor_prefixes t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(arrays_with_return_room root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(descriptor_iteration_return_globals (dec_clock head) next i (path_code _ _ C _ _ Site) Index Iter)
as(d & z & en & last & val & ret & Rd & D & Md & Rp & Id & Me & Body & Mt & G).
assert(R:processor_return_room last mark)by(unfold processor_return_room,heap_ptr_at in *;rewrite <-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D (descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt
(Process head en last ret i Site Active Index Small Rp Id Body R (descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End QdbD.

Module QdbE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaGH QkI Qb1 Qch Qce Qcl Qdx Qay QJ Qad Qae QN QaN.
Open Scope N_scope.

Import Qub QaL Qb4 Qa9 Qan QboH QCB Qat Qaj Qbq.
Import Qaf.
Local Definition output_builder (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(excluded_entry output_builder writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(excluded_entry(bind_key(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_after_loop_room {F}(last caller:state 64 F)site args mark low:
code last=guest_table ->allocated_through low(globals last) ->lreach tx_loop_tail last site caller ->
calls_here site(strlit "build_mpt_indexed")args ->heap_ptr_at caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(first_mark_run (bind_key(strlit "txroot"))(strlit "build_mpt_indexed")tx_loop_tail QaGH.tx_root_allocation last caller site args eq_refl P Here)
as(mid & Pre & Path).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Pre))as Visit.
destruct(observed_output_floor (bind_key(strlit "txroot")) tx_loop_tail last mid QaGH.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)
as(hp & H & Bound & Cap).
pose proof(path_code _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(execution_output_binding mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u & Enter & Rest & _ & _ & Heap & Grow & Hi).
pose proof(lreach_code _ _ _ _ Cm Enter)as Cu.
assert(Seen:output_builder site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>
destruct(observed_output_floor output_builder q u caller site (w2n(heap_next hp(n2w 32))) outside_writers Cu eq_refl ltac:(exists(heap_next hp(n2w 32));split;[exact Heap|lia]) (lreach_reached _ _ _ _ Rest) Seen)as(actual & A & Fit & _)end.
unfold heap_ptr_at in A;rewrite Mark in A;injection A as <-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End QdbE.

Module QbuZ.
Import QaO QaF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qb4 Qbs Qd0 QdQ QU QbB QN QT Qae Qcy.
Open Scope N_scope.
Import QWx QwU QJ Qd5.
Import QLU QcMn QkP Qaf Qaa Qao.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F) tx rc h i:
memory t=memory s ->output_descriptor_prefixes s tx rc h i ->output_descriptor_prefixes t tx rc h i.
Proof. unfold output_descriptor_prefixes,indexed_descriptor_values;intros E;rewrite E;trivial. Qed.
End QbuZ.

Module Qa0p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbK Qbdp Qbdq Qb1 QLG QaG Qfv Qad QZ QeV Qd5 Qf9 QaVo QaK8 Qap QcJ Qaa QJ Qan Qa9 Qb4 Qdk QQ QG QaN Qak Qav Qao QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qch Qce Qcl Qdx Qay QJI QJd QfA QeB Qaf Qaa QdR Qa5 QT Qav Qao.
Import Qa5x QbbL QKj QY Qaj Qci Qc9 QaG.
Import Qbjo Qbjp Qbjq Qub QaL QkI QaGH QaVq Qbjr QaVp QaPB.
Import Qa8d QCB QLU QbuZ QkP QWx QaO QaF QbB.
Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma descriptor_cells_before_top arr mark (top:word 64) i:
w2n arr+16*i<=w2n top ->owned_below(descriptor_prefix_assertion arr mark i)top.
Proof.
intros Fit a(j & J & [->| ->]).
- rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem decoder_keeps_output_prefixes input ctxt s0 k rows d z tx rc mark top i val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached QG.entry_call start receipt_tail rows ->
heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows tx_decoder_body d ->
w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) ->output_descriptor_prefixes d tx rc mark i ->
output_descriptor_prefixes z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run [A B].
assert(Floor:allocated_through(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->indexed_descriptor_values d arr mark i ->indexed_descriptor_values z arr mark i).
{ intros arr Room Before;apply(reached_decode_transaction_frame input ctxt s0 k receipt_tail rows d z (w2n top)(descriptor_prefix_assertion arr mark i) val D
ltac:(pose proof receipt_array_cuts;tauto) Sites At Floor Site (descriptor_cells_before_top arr mark top i Room) Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End Qa0p.

Module Qa93.
Import QdbD QdbE.
Import Q7h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbK Qbdp Qbdq Qb1 QLG QaG Qfv Qad QZ QeV Qd5 Qf9 QaVo QaK8 Qap QcJ Qaa QJ Qan Qa9 Qb4 Qdk QQ QG QaN Qak Qav Qao QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qch Qce Qcl Qdx Qay QJI QJd QfA QeB Qaf Qaa QdR Qa5 QT Qav Qao.
Import Qa5x QbbL QKj QY Qaj Qci Qc9 QaG.
Import Qbjo Qbjp Qbjq Qub QaL QkI QaGH QaVq Qbjr QaVp QaPB.
Import Qa8d QCB QLU QbuZ QkP QWx QaO QaF QbB.
Import Qa0p QboG QboH Qdv QnA.
Definition array_updates_for {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached QG.entry_call start block_body block ->lreach block_body block site caller ->
calls_here site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start receipt_tail rows ->
lreach receipt_tail rows site caller ->has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->
has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
heap_ptr_at caller mark ->w2n top<=w2n mark<=w2n heap_limit ->
(forall head en last ret i,reached receipt_tail rows tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->output_descriptor_prefixes en tx rc mark i ->output_descriptor_prefixes last tx rc mark(i+1)) /\
(forall head last,reached receipt_tail rows tx_loop head ->has_word head(strlit "i")(n2w 0) ->
evaluate(tx_loop,head)=(None,last) ->reached receipt_tail rows tx_loop_tail last ->lreach tx_loop_tail last site caller ->
output_descriptor_prefixes last tx rc mark n ->output_descriptor_prefixes caller tx rc mark n).


Definition execution_output_args(args:list(exp 64)):=Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1.
Definition selected_array_values {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,
reached QG.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
select_args [Var Local key;Var Local(strlit "ntx");Var Local root] ->
calls_here site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
has_word caller key arr ->has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
heap_ptr_at caller mark ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values caller arr mark n.
Theorem selected_values_from_array_updates select_args input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->array_updates_for select_args start ->selected_array_values select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in *.
destruct(initialized_execution_array_rows input ctxt s0 k block site caller args D Sites At Path Here)
as(source & rows & tx & rc & n & top & Pub & Rows & Trail & Tx & Rc & N & _ & _ & Size & Left & Right & Cap & Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ Rows)as C.
assert(C0:code caller=guest_table)by exact(lreach_code _ _ _ _ C Trail).
destruct(execution_descriptor_frontier rows caller site args top C0 Trail Here Heap Cap)as(mark' & H & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Same:n=count).
{ unfold has_word in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process & Post).
destruct(first_mark_run tx_loop_mark(strlit "build_mpt_indexed")receipt_tail(Seq tx_loop tx_loop_tail)rows caller site args eq_refl Trail Here)as(head & Prefix & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial (seq_left_run tx_loop tx_loop_tail head))as Loop.
destruct(final_call_before_withdrawals head caller tx_loop tx_loop_tail site args ltac:(change(~In args []);auto) Rest Here)as(last & Run & _ & Tail).
pose proof(reached_first_ordinal start head M (reached_trans _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:has_word head(strlit "ntx")(n2w n)).
{ unfold has_word in *;rewrite <-(lreach_lkeep (strlit "ntx") (Seq tx_loop tx_loop_tail) head site caller eq_refl Rest);exact N. }
assert(Final:output_descriptor_prefixes last tx rc mark n).
{ apply(bounded_arrays_with_return_room receipt_tail rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(builder_after_loop_room last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(path_code _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(reached_trans _ _ _ _ _ _ Site (active_transaction_iteration u Active))as R.
apply(decoder_keeps_output_prefixes input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap
(reached_trans _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A & B).
destruct Choices as[(-> & _)|(-> & _)];unfold has_word in *;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as <-;assumption.
Qed.
Theorem execution_array_values_from_selected_updates input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->array_updates_for execution_output_args start ->execution_array_values start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(selected_values_from_array_updates execution_output_args input ctxt s0 k D Sites Updates
block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End Qa93.

Module Qbfh.
Import Q7h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbK Qbdp Qbdq Qb1 QLG QaG Qfv Qad QZ QeV Qd5 Qf9 QaVo QaK8 Qap QcJ Qaa QJ Qan Qa9 Qb4 Qdk QQ QG QaN Qak Qav Qao QU Qae QN.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qch Qce Qcl Qdx Qay QJI QJd QfA QeB Qaf Qaa QdR Qa5 QT Qav Qao.
Import Qa5x QbbL QKj QY Qaj Qci Qc9 QaG.
Import Qbjo Qbjp Qbjq Qub QaL QkI QaGH QaVq Qbjr QaVp QaPB.
Import Qa8d QCB QLU QbuZ QkP QWx QaO QaF QbB.
Import Qa0p QboG QboH Qdv QnA.
Import Qa93 QNo Qab.
Definition selected_update_frames {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached QG.entry_call start block_body block ->lreach block_body block site caller ->
calls_here site(strlit "build_mpt_indexed")args ->select_args args ->reached QG.entry_call start receipt_tail rows ->
lreach receipt_tail rows site caller ->has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->
has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
heap_ptr_at caller mark ->w2n top<=w2n mark<=w2n heap_limit ->
(forall head en last ret i,reached receipt_tail rows tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->process_output_layout en tx rc mark i /\process_output_preservation en tx rc mark i) /\
(forall head last,reached receipt_tail rows tx_loop head ->has_word head(strlit "i")(n2w 0) ->
evaluate(tx_loop,head)=(None,last) ->reached receipt_tail rows tx_loop_tail last ->lreach tx_loop_tail last site caller ->
output_descriptor_prefixes last tx rc mark n ->output_descriptor_prefixes caller tx rc mark n).
Definition array_update_frames {F}(start:state 64 F):=selected_update_frames execution_output_args start.
Theorem selected_updates_from_frames {F} select_args(start:state 64 F):
mapped start ->selected_update_frames select_args start ->array_updates_for select_args start.
Proof.
intros M Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound.
destruct(Frames block rows site caller args tx rc mark top n Block Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bound)as(Step & Post).
split;[|exact Post];intros head en last ret i H Active Index Small Body Ix Run Room Pair.
destruct(Step head en last ret i H Active Index Small Body Ix Run Room)as(Layout & Frame).
pose proof(reached_trans _ _ _ _ _ _ Rows H)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ AtHead (active_transaction_iteration head Active))as AtIter.
exact(process_transaction_appends_outputs en last ret tx rc mark i
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ AtIter Body)) Ix Layout Frame Pair Run).
Qed.

Theorem initialized_array_updates_from_frames {F}(start:state 64 F):
mapped start ->array_update_frames start ->array_updates_for execution_output_args start.
Proof. exact(selected_updates_from_frames execution_output_args start). Qed.
End Qbfh.

Module QdbF.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QanM.
Import QaWe QbQ.
Import Qchx Q7t QxL QapV.
Import QVl.
Theorem classify_published_inputs {F}(start:state 64 F):
mapped start ->
(forall st ls rt,reached QG.entry_call start indexed_set_call st ->
QJ.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt ->setter_published_tree(set_locals ls(dec_clock st))) ->
witness_setters_owned start ->forall st,reached QG.entry_call start setter_body st ->setter_published_tree st.
Proof.
intros M Indexed Witness st Site.
destruct setter_call_origins as(Decl & Parents).
destruct(reached_incoming _ _ _ Decl Parents QG.entry_call start st setter_body (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ setters_are_statements QG.entry_call start p u (proj1 M) eq_refl Seen) as No.
destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> ->];[|discriminate No].
lazymatch type of Seen with reached _ _ ?stmt _=>
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen (eq_refl:calls_named(strlit "mpt_set")stmt=true)) as Member;
pose proof(proj1(List.forallb_forall _ _) (proj1 all_setter_call_classes) stmt Member) as Class;
apply Bool.orb_true_iff in Class as[Idx|Other] end.
- pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Idx) as In;rewrite(proj2 all_setter_call_classes) in In.
destruct In as[Eq|[]];injection Eq as K Args;subst.
exact(Indexed u ls rt Seen Enter).
- lazymatch type of Seen with reached _ _ (panLang.Call ?kind _ ?args) _=>
destruct args as[|x [|a [|b [|c [|d rest]]]]];try discriminate Other;
destruct x;try discriminate Other;destruct v;try discriminate Other;destruct rest;try discriminate Other;
cbn [witness_set_call] in Other;apply Bool.orb_true_iff in Other as[Oh|Oh];apply bool_decide_spec in Oh;
destruct(Witness kind m a b c d u ltac:(auto) Seen) as(h & H & Own);
exact(caller_publishes_setter u h _ a b c d ls rt (path_code _ _ (proj1 M) _ _ Seen) H Own Enter) end.
Qed.
End QdbF.

Module QcMp.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QaWe QbQ.
Import Qbe9 Q7t QcN.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import QcR.
Import QbuC Qa76 QS9.
Import QaOM QbUB Qbg1 Qai.

Import Qfv Qav Qak Qad QaL QaWj QfA Qbx4 QbbI QeB Qadp QaWi Qs4 QdQ.
Import QaNP QafN QQ.
Import Qchx Qbjm QKj Qa8c QchZ QMX QHf QaWe Qacn QbBD QEN QaiE Qd5.
Definition live_indexed_descriptors {F}(start s:state 64 F):Prop:=exists h arr n,
has_word s(strlit "m")h /\typed_root_handle s h /\has_word s(strlit "slice_arr")arr /\has_word s(strlit "n")(n2w n) /\
n<=2^32 /\w2n arr+16*n<=w2n h /\indexed_descriptor_values s arr h n /\(0<n ->start_key_before start arr).

Theorem reached_indexed_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall init,reached QG.entry_call start initialized_index init ->live_indexed_descriptors start init) ->
forall s,reached QG.entry_call start index_loop s ->live_indexed_descriptors start s.
Proof.
intros D start Init s Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
remember(clock start-clock s)as fuel eqn:T;revert s Site T.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct indexed_loop_sites as((Dispatch & Parents) & Sites & Route).
destruct(reached_incoming _ _ _ Dispatch Parents QG.entry_call start s index_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked)as In;rewrite Sites in In;destruct In as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route(proj1 M)At)as(init & Hit & q & en & [= <-] & Decl & _ & <-).
destruct(Init init Hit)as(h & arr & count & H & Tree & A & N & Cap & Room & Values & Key).
inversion Decl;subst;exists h,arr,count;split;[|split;[exact Tree|split;[|split;[|exact(conj Cap(conj Room(conj Values Key)))]]]];
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
- inversion Edge;subst.
assert(Run:evaluate(trie_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked trie_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(path_clock_bound _ _ _ _ At)as C.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl)as(h & arr & count & H & Tree & A & N & Cap & Room & Values & Key).
assert(Row:reached QG.entry_call start trie_row(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
match goal with G:eval before _=Some(ValWord w), NZ:w<>n2w 0 |- _=>destruct(lower_true before _ _ _ G NZ)as(ix & up & Ix & U & Lt)end.
change(FLOOKUP(locals before)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:has_word before(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(installed_index_workspace start(dec_clock before)trie_row M B eq_refl Row)as(key & K & Kr & _).
destruct(initialized_execution_index_rows input ctxt s0 k D (dec_clock before)s h arr count(w2n ix) Row H Tree A N Iw Lt Cap Room Values
(ex_intro _ key(conj Kr(Key ltac:(lia)key K)))Run)as(Tu & Vu).
exists h,arr,count;split;[|split;[exact Tu|split;[|split;[|exact(conj Cap(conj Room(conj Vu Key)))]]]];
unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key trie_row eq_refl _ _ _ Run Logic.I);assumption end.
Qed.
Theorem indexed_publications_from_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall init,reached QG.entry_call start initialized_index init ->live_indexed_descriptors start init) ->
forall st ls rt,reached QG.entry_call start indexed_set_call st ->
QJ.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt ->setter_published_tree(set_locals ls(dec_clock st)).
Proof.
intros D start Init st ls rt Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ index_encoder_path(proj1 M)Site)as(row & Row & Path).
destruct(recover_sole_parent _ _ _ _ _ index_loop_parents(proj1 M) Row eq_refl)as(head & At & Edge).
destruct(reached_indexed_descriptors input ctxt s0 k D Init head At)as(h & arr & n & H & Tree & _).
exact(indexed_iteration_setter start head row st h ls rt M (declaration_base _ _ _ D) At H
(indexed_graph_owns_forest head h(indexed_path_graph_valid head h(structural_typed_handle head h Tree)))Edge Path Enter).
Qed.
End QcMp.

Module Qb8O.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaXI QcuT QcuV QaNP Qbx3 QfA Qfv Qad Qae QcN QG Qa9 QJ Qan Qaf QT QN QU Qav Qak Qai Qac Qbya QdR.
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

Import QKj Qa8c QJd Qb1a QboE Qbru Qa4a Qc9 Qfb Qdk QQ.
Import QaPB Qavt QCH Qbr Qx4 QcJ Qak QcN Qfv.
Import QaV.
Local Abbreviation builder:=(function_body guestFn_build_mpt_indexed).
Theorem all_indexed_descriptor_inputs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_index_entries start ->
forall entry,reached QG.entry_call start builder entry ->execution_index_inputs start entry.
Proof.
intros D start Sites Exec entry At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_builder_owner start entry (proj1 M) At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:builder_argument_bounds start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(initialized_header_transaction_inputs input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(initialized_header_withdrawal_inputs input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(builder_input_from_arguments start c xs ls (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Lex) Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
exists mark,arr,n;split;[exact Fields|split;[|exact Cap]].
intros Pos key K;destruct(Order Pos)as[Before|Bound];[|exact(Bound key K)].
destruct index_row_after_init_checks as(Closed & Init & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init (eq_refl:before_cut tail_marker index_key_writer_site outside_header_index builder=false) At)
as(p & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st builder entry D Reach Sub)as(actual & bs & Key & Bs & Earlier).
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord actual))in Key.
rewrite K in Key;injection Key as <-. destruct Table as(record & tab & B & _ & _ & First & Last & _).
rewrite Bs in B;injection B as <-;lia.
- rewrite Eq;exact(Exec u q c xs ls To Lex Here Enter A).
Qed.
End Qb8O.

Module QdbG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcuU QaWi QbOP QfA Qfv Qad QaWj QaNP QaOM QHf QcN Qae9 QaiE QcX Qma Qes Qao QG QJ QdR Qaf Qaa Qan Qa9 QU QT QN Qak Qdk Qav Qai Qap QQ QaM Qacn QPX Qae QCt QbBE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QcMp Qb8O QKj QaPB Qa0 Qbq QcJ QbBD Qd5 QxL.
Local Abbreviation builder:=(function_body guestFn_build_mpt_indexed).
Local Example index_prefix:unique_route[binding_tail;binding_tail]index_init_marker builder initialized_index.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem descriptor_seed_at_index input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_index_entries start ->
forall init,reached QG.entry_call start initialized_index init ->live_indexed_descriptors start init.
Proof.
intros D start Sites Exec init At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ index_prefix(proj1 M)At)
as(entry & Visit & q & en & [= <-] & Mark & p & u & [= <-] & New & _ & <-).
destruct(all_indexed_descriptor_inputs input ctxt s0 k D Sites Exec entry Visit)as(mark & arr & n & Fields & Order & Fit).
pose proof Fields as(Hp & _);pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
pose proof(child_code _ _ _ _ C Mark)as Code.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_prefix C Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ installed_index_init Code New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of At with reached _ _ _ ?st=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D)At)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals u)key=FLOOKUP(locals entry)key).
{ intros key [<-|[<-|[]]];unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory u a=memory entry a)by(intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia).
destruct(matched_descriptor_entry entry u mark arr n Fields Keys Old)as(Arr & N & V).
destruct Fields as(_ & _ & _ & Small & Space & _).
exists mark,arr,n;split;[exact H|split;[|exact(conj Arr(conj N(conj Small(conj Space(conj V Order)))))]].
apply(join_indexed_root_fields u mark(empty_index_path_graph u mark Owned));exact(empty_index_root_fields u mark Owned).
Qed.
End QdbG.

Module QboI.
Import Base.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QdbF QcMp QdbG QaPB Qdk QG Qaa QJ QxL QVl QapV QQ Qav Qak QN QT Qms.
Import QmP.
Local Opaque guestAst evaluate guest_table.
Theorem initialized_setter_publication input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_index_entries start ->witness_setters_owned start ->
forall st,reached QG.entry_call start setter_body st ->setter_published_tree st.
Proof.
intros D start Sites Exec Witness st Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(classify_published_inputs start M
(indexed_publications_from_descriptors input ctxt s0 k D(descriptor_seed_at_index input ctxt s0 k D Sites Exec)) Witness st Site).
Qed.
End QboI.

Module Qpk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qaa Qe8 QnX Qiy QiC QlR Qtt QlA Qih QbP QnS Qah.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Local Opaque guestAst guest_table evaluate.
Import QrH QyZ QEL Qaf.
Import QuP Qc1 QiQ QjK Qru Q0s QaB QY.
Import alignment.
Import Parameters.
Import QGI.
Import Qdy Qai Qfb QbN QbJ6 Qabq.

Import Qxm QG2 QeS QeW Qj4 QmT QaP Qsd Qdk Qak Qav QoA.
Import SourceSemantics.

Import Qv4 QhV QbE.
Definition timed_driver_meter {F}(start:state 64 F):=forall lower,
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall s,lower<=clock s+1 -> reached QG.entry_call start driver_body s ->exists n,reflected_potential 1 s=Some n.
Lemma singleton_meter_structure {F}(s:state 64 F)n:reflected_potential 1 s=Some n ->root_structure s.
Proof.
unfold reflected_potential,active_pointer;intro H.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate H;
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate H.
cbn [read_frames] in H;destruct(bool_decide(load_table(memory s)rec 16=n2w 0))eqn:K;try discriminate H.
apply bool_decide_spec in K;exists ev,rec;split;[exact E|split;[exact R|]].
unfold gas_cell;rewrite <-K;apply loaded_word.
Qed.



Import QNu.
End Qpk.

Module Qb8P.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QbU QaN Qhn ProtectedGlobal QdS.
Import QaWa Qiu Qp1 Qso.
Import QbiV Qgh Qjr Qcl QcK Qce QhL QcB Qay Qav.
Import QbP Qtl Qab Qbc.
Import QgV Qm3 Qajr Qlm Qad1 Qlo Qa8 Qac.
Lemma decoder_alloc_prefix {F}(s u:state 64 F) name n tail hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached(DecCall name One(strlit "alloc")[Const n]tail)s input_call u ->
exists d,reached tail d input_call u /\memory d=memory s /\has_word d name hp /\
heap_ptr_at d(heap_next hp n) /\w2n hp+w2n n<=w2n(heap_next hp n)<=w2n heap_limit /\code d=guest_table.
Proof.
intros C Hp Hi Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?b ?st _ _=>exact(decoder_excluded b st u C (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ C En eq_refl) More) end end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Lookup & _)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite C in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)as(m & [= <-] & Narg & ->).
lazymatch goal with B:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
destruct(heap_alloc_return en fin n rv C Narg B)as(p & At & Room & Bound & -> & Mem & G);
assert(Cf:code fin=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C))end.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as <-.
eexists;split;[exact More|split;[exact Mem|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split;[unfold heap_ptr_at;cbn[globals set_var set_locals];rewrite G,FLOOKUP_UPDATE;reflexivity|auto]]]].
Qed.
Lemma decoder_declaration_frame {F}(s u:state 64 F) name sh e tail:
reached(Dec name sh e tail)s input_call u ->exists d,reached tail d input_call u /\state_frame d=state_frame s.
Proof.
intro Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst;eexists;split;[exact More|reflexivity].
Qed.
Lemma input_suffix_frame {F}(s u:state 64 F): code s=guest_table ->reached(Seq input_call after_decode)s input_call u ->s=u.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- destruct(reach_first _ _ _ _ More)as[(_ & ->)|(q & z2 & Edge2 & Rest)];[reflexivity|];inversion Edge2;subst.
+ lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of Rest with reached ?b ?st _ _=>exact(decoder_excluded b st u C (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ C En eq_refl) Rest) end end.
+ exfalso;eapply decoder_excluded;[eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge2]]|exact(eq_refl:excludes_site decode_mark after_memory_init decode_handler=true)|exact Rest].
- exfalso;eapply decoder_excluded;[eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge]]|exact(eq_refl:excludes_site decode_mark after_memory_init after_decode=true)|exact More].
Qed.

Theorem post_fork_input_word {F}(s u:state 64 F)addr:
code s=guest_table ->allocated_through(w2n addr+8)(globals s) ->reached post_fork s input_call u ->
memory u addr=memory s addr /\allocated_through(w2n addr+8)(globals u).
Proof.
intros C (hp & H & Low & Hi) Path.
destruct(decoder_alloc_prefix s u _ _ _ hp C H Hi Path)as(b & B & Mb & _ & Hb & Lb & Cb).
destruct(decoder_alloc_prefix b u _ _ _ _ Cb Hb (proj2 Lb) B)as(d & D & Md & Z & Hd & Ld & CodeAtCall).
destruct Lb as(Rb & CapB);destruct Ld as(Rd & CapD);change(w2n hp+256<=w2n(heap_next hp(n2w 256)))in Rb;change(w2n(heap_next hp(n2w 256))+32<=w2n(heap_next(heap_next hp(n2w 256))(n2w 32)))in Rd.
change(reached(Seq clear_z32 (Dec (strlit "si") One (Const(n2w 0))(Dec(strlit "err_code")One(Const(n2w 0))(Seq input_call after_decode))))d input_call u)in D.
destruct(reach_first _ _ _ _ D)as[(Bad & _)|(q & z & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- exfalso;eapply decoder_excluded;[exact CodeAtCall|exact(eq_refl:excludes_site decode_mark after_memory_init clear_z32=true)|exact More].
- lazymatch goal with E:evaluate(clear_z32,d)=(None,?m) |- _=>
destruct(dynamic_clear_range d m (Var Local(strlit "z32")) (Const(n2w 32)) _ 32 CodeAtCall Z eq_refl ltac:(vm_compute;reflexivity) ltac:(eapply N.le_trans;[exact Rd|apply N.lt_le_incl,w2n_lt]) E)as(_ & Gz & Mem);
assert(Cz:code m=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ E)CodeAtCall))end.
destruct(decoder_declaration_frame _ _ _ _ _ _ More)as(x & X & Fx).
destruct(decoder_declaration_frame _ _ _ _ _ _ X)as(y & Y & Fy).
assert(Cy:code y=guest_table)by(exact(eq_trans(f_equal (@code 64 F)Fy)(eq_trans(f_equal (@code 64 F)Fx)Cz))).
destruct(input_suffix_frame y u Cy Y).
pose proof(eq_trans(f_equal (@memory 64 F)Fy)(f_equal (@memory 64 F)Fx))as My.
pose proof(eq_trans(f_equal (@globals 64 F)Fy)(f_equal (@globals 64 F)Fx))as Gy.
change(memory y=memory z)in My;change(globals y=globals z)in Gy;split.
+ rewrite My,Mem by(left;lia);rewrite Md,Mb;reflexivity.
+ rewrite Gy,Gz;eexists;split;[exact Hd|lia].
Qed.
End Qb8P.

Module QcMq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaiC.
Import Q9c Qadm.
Import Q79.
Import QaiR.
Import Q9e Q9d.
Import Qaaf.
Import Qabo Q3c.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb Qafz QlN Qabm Q45.
Import QanB Qabp Qaf9 QAw.
Import Qahw QahO QahN QafM.
Import QaiS Qahv Qlm Qly Qm3 Qnt.
Import Qad1 Qb7s Qb0e QgV Qbc.
Import Qajr Qb8P.
Definition enters_input_sequence(p:prog 64):=forall F root(start s u:state 64 F),code start=guest_table ->reached root start p s ->reached p s input_call u ->reached root start (Seq input_call after_decode)u.
Lemma input_sequence_skip a b:excludes_site decode_mark after_memory_init a=true ->enters_input_sequence b ->enters_input_sequence(Seq a b).
Proof.
intros X B F root start s u C At Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|].
inversion E;subst;[exfalso;exact(decoder_excluded _ _ _ (path_code _ _ C _ _ At) X T)|].
eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma input_sequence_decl k sh e b:enters_input_sequence b ->enters_input_sequence(Dec k sh e b).
Proof.
intros B F root start s u C At Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|].
inversion E;subst;eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma input_sequence_alloc k sh args b:enters_input_sequence b ->enters_input_sequence(DecCall k sh(strlit "alloc")args b).
Proof.
intros B F root start s u C At Path;pose proof(path_code _ _ C _ _ At)as Cs.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & st & E & T)];[discriminate Bad|];inversion E;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>exfalso;lazymatch type of T with reached ?body ?en _ _=>exact(decoder_excluded body en u Cs (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ Cs En eq_refl) T)end end.
- eapply B;[exact C|eapply reached_child;[exact At|exact E]|exact T].
Qed.
Lemma input_sequence_here:enters_input_sequence(Seq input_call after_decode).
Proof. intros F root start s u C At Path;rewrite <-(input_suffix_frame s u (path_code _ _ C _ _ At) Path);exact At. Qed.
Lemma main_enters_input_sequence:enters_input_sequence(function_body guestFn_main).
Proof. repeat first[exact input_sequence_here|apply input_sequence_skip;[reflexivity|]|apply input_sequence_alloc|apply input_sequence_decl]. Qed.
Theorem reached_decoder_return {F}(start d c:state 64 F):
code start=guest_table ->reached QG.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached QG.entry_call start after_decode c.
Proof.
intros C At Run;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(R:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
eapply reached_child;[eapply main_enters_input_sequence;[exact C|exact R|exact Tail]|apply seq_right_run;exact Run].
Qed.
End QcMq.

Module Qbjs.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ Qcb QcL Qbh Qch QcK Qcl Qaf.
Import QgV Qap QU Qhe QdV QcI QcU QdX.
Import QcC.
Import QdF Qwl.
Import Qns.
Definition fork_target_mark(p:prog 64):=List.existsb(fun k=>target_allocation k p)system_target_globals.
Lemma before_target_nibble {F} a b(s u:state 64 F) p:fork_target_mark p=true ->List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true ->code s=guest_table ->
fork_target_mark(Seq a b)=false ->excludes_site fork_target_mark before_database_calls a=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros Mark Early C Off Clean Path.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem fork_alloc_after_nibble {F}(start u:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->
fork_target_mark p=true ->reached QG.entry_call start p u ->
exists buf,FLOOKUP(globals u)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals u).
Proof.
intros M Base Mark Path.
assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[rewrite <-Bad in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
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
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ fork_target_mark ltac:(vm_compute;reflexivity) Marks Writes Floor p u T5 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qbjs.

Module QbKC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import QgV QdF.
Import Qns Qbjs.
Example fork_sponge_checks:
forallb(excluded_entry fork_target_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry fork_target_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_target_sponge {F} a b (s dest:state 64 F) p:
code s=guest_table ->fork_target_mark(Seq a b)=false ->excludes_site fork_target_mark early_calls a=true ->fork_target_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 fork_sponge_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem fork_alloc_after_sponge {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fork_target_mark p=true ->reached QG.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_target_sponge first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_target_sponge sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_target_sponge sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ fork_target_mark (proj2 fork_sponge_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QbKC.

Module QdbH.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ Qcb QcL Qbh Qch QcK Qcl Qaf.
Import QgV Qap QU Qhe QdV QcI QcU QdX.
Import QcC.
Import QdF Qwl.
Import Qns.
Import Qbjs QafN QbBx.
Theorem fork_target_index_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable fork_target_mark ltac:(vm_compute;reflexivity) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End QdbH.

Module Qb8Q.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QaN Qhn ProtectedGlobal QdS Qtl.
Import Qab Qaa QbxW QaWa Qq4 Qce QgZ QbU QaB4 Qav QhL Qem.
Import Qns Qbjs QbKC Qcb Qap QaW.
Import alignment.
Import QdbH Qfv.
Theorem returned_fork_target_descriptor_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall hdr,descriptor_order start hdr ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_index_workspace start u _ M B Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|].
intro hdr;right;intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End Qb8Q.

Module Qa1A.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QaN Qhn ProtectedGlobal QdS Qtl.
Import Qab Qaa QbxW QaWa Qq4 Qce QgZ QbU QaB4 Qav QhL Qem.
Import Qns Qbjs QbKC Qcb Qap QaW.
Import alignment.
Import Qhe QhY.
Definition target_allocation_nibble_check k:=keeps_key nibble_key after_mpt_calls (Seq(allocate_global_bytes k 24)(target_suffix k)).
Example target_allocation_nibble_checks:forallb target_allocation_nibble_check system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returned_fork_target_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr nib,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)nibble_key=Some(ValWord nib) /\aligned 3 ptr /\w2n nib+64<=w2n ptr /\w2n sponge_frontier<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_alloc_after_nibble start u _ M B Chosen Reach)as(nib & Nib & nbase & NH & NLo & _).
destruct(fork_alloc_after_sponge start u _ M B Chosen Reach)as(sbase & SH & SLo & _).
unfold heap_ptr_at in H;rewrite H in NH,SH;injection NH as <-;injection SH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,nib;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split].
- pose proof((proj1(forallb_forall _ _))target_allocation_nibble_checks key Member)as Q.
rewrite(run_keeps_key _ _ (proj1 nibble_key_checked) (_,u) (proj1 Mu) Q _ _ Body);exact Nib.
- exact(conj Al(conj NLo SLo)).
Qed.
End Qa1A.

Module QciD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QU Qbs QmX Qah ProtectedGlobal QmV Qew Qns QbFH Q2d QHL.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Lemma reached_system_fork_frame {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
reached QG.entry_call start post_fork last /\state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(reached_child _ _ _ _ _ _ From Edge)|split;[exact Frame|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]]].
Qed.
End QciD.

Module QciE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaiC.
Import Q9c Qadm.
Import Q79.
Import QaiR.
Import Q9e Q9d.
Import Qaaf.
Import Qabo Q3c.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb Qafz QlN Qabm Q45.
Import QanB Qabp Qaf9 QAw.
Import Qahw QahO QahN QafM.
Import QaiS Qahv Qlm Qly Qm3 Qnt.
Import QapC Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc.
Import QBt.
Import Qbr Qex Qatn.
Import QdW Qew Qnq.
Definition system_crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->system_body_marker p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma system_crosses_sequence a b:system_body_marker(Seq a b)=false ->excludes_site system_body_marker outside_system a=true ->
system_crosses_decoder b ->system_crosses_decoder(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma system_crosses_declaration k sh e b:system_crosses_decoder b ->system_crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma system_crosses_allocation k sh args b:system_body_marker(DecCall k sh(strlit "alloc")args b)=false ->
system_crosses_decoder b ->system_crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ (proj1 header_excludes_system) q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma system_crosses_input:system_crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem post_fork_crosses_decoder:system_crosses_decoder post_fork.
Proof. repeat first[exact system_crosses_input|apply system_crosses_sequence;[reflexivity|reflexivity|]|apply system_crosses_allocation;[reflexivity|]|apply system_crosses_declaration]. Qed.
End QciE.

Module QciF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaiC.
Import Q9c Qadm.
Import Q79.
Import QaiR.
Import Q9e Q9d.
Import Qaaf.
Import Qabo Q3c.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb Qafz QlN Qabm Q45.
Import QanB Qabp Qaf9 QAw.
Import Qahw QahO QahN QafM.
Import QaiS Qahv Qlm Qly Qm3 Qnt.
Import QapC Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc.
Import QanC QamX QaUj QtM.
Import QcLC Qcun.
End QciF.

Module QdbI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaUj.
Import Qaif.
Definition ssz_offset_buffer {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\allocated_through(w2n scratch+64)(globals s).
Theorem initialized_ssz_offset_buffer {F}(s t:state 64 F) ret:mapped s ->ssz_offset_buffer s ->
evaluate(function_body guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->ssz_offset_buffer t.
Proof.
intros M (old & S & hp & H & Gap & Fit) E.
change(evaluate(Seq ssz_initial_guard (Seq(allocate_global_bytes(strlit "ssz_len_chunk")32)(Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(ssz_initial_guard,s)) as[r a] eqn:Guard in E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) ssz_initial_guard eq_refl s a r (proj1 M) Guard) as Data.
destruct r as[r|] in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(mapped_preserved _ _ _ _ Guard M) as Ma;destruct(returning_sequence(allocate_global_bytes(strlit "ssz_len_chunk")32) _ a t ret eq_refl E) as(b & First & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "ssz_offs")64) _ b t ret eq_refl E1) as(c & Second & Tail).
destruct(allocate_global_layout a b _ 32 hp (proj1 Ma) ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H) Fit eq_refl First) as(Room1 & Hi1 & _ & G1).
set(scratch:=heap_next hp(n2w 32)) in *;pose proof(mapped_preserved _ _ _ _ First Ma) as Mb.
destruct(allocate_global_layout b c _ 64 scratch (proj1 Mb) ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity) Hi1 eq_refl Second) as(Room2 & Hi2 & _ & G2).
pose proof(mapped_preserved _ _ _ _ Second Mb) as Mc.
assert(Floor:allocated_through(w2n scratch+64)(globals c)) by(exists(heap_next scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(run_keeps_key _ _ ssz_allocations_preserve_offsets (ssz_after_offsets,c) (proj1 Mc) eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(credit_check_sound _ (unrelated_heap_floor _) allocator_only (allocator_heap_floor _) ssz_after_offsets eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End QdbI.

Module QdbJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import Qaif Qahc QgV QcU Qlm.
Import QdbI QcJ Qbjs Qad1 Qcb Qhe.
Theorem fork_target_ssz_workspace {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->
fork_target_mark p=true ->reached QG.entry_call s p u ->ssz_offset_buffer u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_target_nibble first_initializer _ entry u p Mark Early C eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(before_target_nibble sha_start _ a u p Mark Early Ca eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(before_target_nibble sponge_start _ b u p Mark Early Cb eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(before_target_nibble ssz_start after_ssz_startup c u p Mark Early Cc eq_refl eq_refl T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & Pre & Post & PostSafe & Ex & NoInit & Marks & Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:ssz_offset_buffer c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(64<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_ssz_offset_buffer (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+64) Cz _ fork_target_mark ltac:(vm_compute;reflexivity) Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End QdbJ.

Module QciG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QaN Qhn ProtectedGlobal QdS Qtl.
Import Qab Qaa QbxW QaWa Qq4 Qce QgZ QbU QaB4 Qav QhL Qem.
Import Qns Qbjs QbKC Qcb Qap QaW.
Import alignment.
Import QdbJ Qad1.
Definition target_ssz_check k:=keeps_key(strlit "ssz_offs")after_ssz_calls(Seq(allocate_global_bytes k 24)(target_suffix k)).
Example target_ssz_checks:forallb target_ssz_check system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returned_fork_target_ssz_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord scratch) /\w2n scratch+64<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_ssz_workspace start u _ M B Zero Chosen Reach)as(scratch & Word & hs & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct workspace_path_checks as(_ & _ & ClosedSSZ & _).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(run_keeps_key _ _ ClosedSSZ (_,u) (proj1 Mu) Q _ _ Body);exact Word.
Qed.
End QciG.

Module QcMr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaiC.
Import Q9c Qadm.
Import Q79.
Import QaiR.
Import Q9e Q9d.
Import Qaaf.
Import Qabo Q3c.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb Qafz QlN Qabm Q45.
Import QanB Qabp Qaf9 QAw.
Import Qahw QaQz Qow.
Import QcLB.
Definition stateless_input_word_bytes input (start final:state 64 HostMemory) base scratch addr (cell:word_lab 64):=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,memory entry addr=cell /\reached QG.entry_call start stateless_decoder_body entry /\
evaluate(stateless_decoder_body,entry)=(Some(panSem.Return ret),last) /\memory final=memory last /\
has_word entry(strlit "p")base /\has_word entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at entry si /\
input_window entry base input 0 (guest_input_length input) /\
w2n scratch+32<=w2n base /\w2n base+guest_input_length input+8<=w2n si /\w2n si<=w2n heap_limit /\guest_input_length input<=134217712.
Theorem returning_input_word_bytes input (start s t:state 64 HostMemory) base scratch addr ret:
mapped start ->reached QG.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
stateless_input_word_bytes input start t base scratch addr (memory s addr).
Proof.
intros M R Hp Sc Low Below Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(returned_blob_preserves_older_word input base addr en z val C Hp Fit Below Al Oracle Host Dom Call)as Keep end.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(returned_input_bytes input base en z val C Hp Al BE Oracle Host Dom Call)) as Bytes;destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact Keep|];split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End QcMr.

Module QciH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QaiC.
Import Q9c Qadm.
Import Q79.
Import QaiR.
Import Q9e Q9d.
Import Qaaf.
Import Qabo Q3c.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb Qafz QlN Qabm Q45.
Import QanB Qabp Qaf9 QAw.
Import Qahw QahO QahN QafM.
Import QaiS Qahv Qlm Qly Qm3 Qnt.
Import QapC Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc.
Import QbOw QbxH QaQz Qow.
Import QHL QcMr Qcun.
Theorem guest_decoder_word_bytes input (start s t:state 64 HostMemory) base scratch addr ret:
mapped start ->reached QG.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
stateless_input_word_bytes input start t base scratch addr(memory s addr).
Proof.
intros M R Hp Sc Gap Below Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
rewrite <-(host_precheck_older_word s a scratch addr (proj1 Ms) Sc Gap Pre).
exact(returning_input_word_bytes input start a t base scratch addr ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) ltac:(lia) Below Fit (eq_trans(reached_byte_order _ _ _ _ Ra) BE) Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_word_bytes input(start s t:state 64 HostMemory)base scratch addr:
mapped start ->reached QG.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
stateless_input_word_bytes input start t base scratch addr(memory s addr).
Proof.
intros M Site Hp Sc Gap Below Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(guest_decoder_word_bytes input start en u base scratch addr rv M At Hp Sc Gap Below Fit BE Al O H Dom Run) as Bytes end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exact Bytes.
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Theorem installed_decoder_word_bytes input ctxt s0 k s t base scratch addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
heap_ptr_at s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->w2n addr+8<=w2n base ->
stateless_input_word_bytes input (set_clock k s0) t base scratch addr(memory s addr).
Proof.
intros D At Run Hp Sc Gap Below;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & Fit & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exact(main_decoded_word_bytes input start s t base scratch addr M At Hp Sc Gap Below Fit (declarations_byte_order _ _ _ D) Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
End QciH.

Module Qb8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat QaNK Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qow Qoo Qaj QlF QaC.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbxH Qak Qlm Qxl.
Import QHL QbOw QlN QbJZ Qb7P QaSv QaI Qae Qab.
Import QcMr.
Definition request_decoder_word_view input (start final:state 64 HostMemory) base scratch addr (cell:word_lab 64):=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in let np:=(base+n2w 18)%w in
exists b z n ret,memory b addr=cell /\reached QG.entry_call start request_payload_declarations b /\
evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),z) /\memory final=memory z /\
has_word b(strlit "np")np /\has_word b(strlit "nlen")n /\has_word b(strlit "si")si /\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at b pl /\
w2n np+w2n n<=w2n si /\w2n scratch+32<=w2n np /\w2n si+96<=w2n pl /\w2n pl<=w2n heap_limit /\
input_window b np input 18 (w2n n).
Theorem decoded_request_word_view input (start final:state 64 HostMemory) base scratch addr cell:
mapped start ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->stateless_input_word_bytes input start final base scratch addr cell ->payload_start input=62 /\request_decoder_word_view input start final base scratch addr cell.

Proof.
intros M AddrLo AddrHi (en & last & ret & Incoming & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
set(n:=n2w(LENGTH input):word 64) in *;change(guest_input_length input) with (w2n n) in *.
change(w2n si<=2952790016) in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n) by(unfold stop;rewrite <- (n2w_w2n n) at 1;apply frame_slot_offset;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64) by(change(w2n scratch+16<18446744073709551616);lia).
destruct(checked_outer_input input start en last scratch base n stop ret M Visit Sc ltac:(lia) P Len ltac:(lia) Bytes Ev)
as(First & outer & R1 & E1 & G1 & P1 & N1 & Fit1 & Cells1).
destruct(outer_allocation_data start outer last scratch (base+n2w 2)%w (n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G1;exact Hp) P1 N1 ltac:(lia) Cap Fit1 E1)
as(alloc & done1 & wit & R2 & E2 & M1 & G2 & P2 & O & W & Fit2 & Cells2).
destruct(allocated_request_words start alloc done1 scratch (base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G2,G1;exact Hp) P2 O W ltac:(lia) Cap E2)
as(b & done2 & R3 & E3 & M2 & G3 & SiRoom & Hi & Si & Np & Nlen & Min & Cells3).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16) with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18) by(apply frame_slot_offset;change(w2n base+18<18446744073709551616);lia).
assert(Window:input_window b (base+n2w 18)%w input (request_start input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes (18+j) ltac:(lia)) as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j)) by(apply frame_slot_offset;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j /\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j /\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8) by(apply frame_slot_offset;lia).
assert(Dom:memaddrs b=memaddrs en) by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en) by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by (try lia;intro Eq;apply(f_equal w2n) in Eq;lia);exact Original. }
pose proof(checked_payload_start input start b done2 scratch (base+n2w 18)%w (wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc) Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia) E3) as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[rewrite Cells3,Cells2,Cells1 by(try lia;intro Eq;apply(f_equal w2n)in Eq;rewrite ?frame_slot_offset in Eq by lia;lia);exact Incoming|];split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem (eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold heap_ptr_at;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
End Qb8R.

Module QdbK.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ Qcb QcL Qbh Qch QcK Qcl Qaf.
Import QgV Qap QU Qhe QdV QcI QcU QdX.
Import QcC.
Import QdF Qwl.
Import Qns.
Import Qbjs QafN QbBx.
Theorem fork_target_hash_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable fork_target_mark ltac:(vm_compute;reflexivity) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End QdbK.

Module QdbL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QaN Qhn ProtectedGlobal QdS Qtl.
Import Qab Qaa QbxW QaWa Qq4 Qce QgZ QbU QaB4 Qav QhL Qem.
Import Qns Qbjs QbKC Qcb Qap QaW.
Import alignment.
Import QdbK QcJ Qfv.
Theorem returned_fork_target_hash_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_hash_workspace start u _ M B Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|].
intros idx' Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End QdbL.

Module Q4G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QU Qbs QmX Qah ProtectedGlobal QmV Qew Qns QbFH Q2d QHL.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb8Q Qfv QaN Qbov Qa1A Qap Qcb QaB4.
Theorem allocated_system_lookup_word {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->
List.In key system_target_globals ->
exists p last nib, (forall hdr,descriptor_order start hdr p) /\ FLOOKUP(globals last)nibble_key=Some(ValWord nib) /\ w2n nib+64<=w2n p /\ w2n sponge_frontier<=w2n p /\ allocated_through(w2n p+24)(globals last) /\ reached post_fork last sys s /\ FLOOKUP(globals s)key=Some(ValWord p) /\
forall q probe,reached QG.entry_call start q probe ->memory probe p=memory last p ->installed_index_miss probe p.
Proof.
intros M Base Site K;destruct(system_fork_frame start s (proj1 M) Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(returned_target_prefix start u v key ret K M Base At Run)as(p & hi & Ptr & Al & Fit & Bytes & Flag).
destruct(returned_fork_target_order start u v key ret K M Base At Run)as(q & nib & Q & Nib & _ & Lo & Sp).
rewrite Ptr in Q;injection Q as <-.
destruct(returned_fork_target start u v key ret K M Base At Run)as(q & Q & _ & Room).
rewrite Ptr in Q;injection Q as <-.
pose proof(f_equal (@globals 64 F)Frame:globals last=globals v)as G.
destruct(returned_fork_target_descriptor_order start u v key ret K M Base At Run)as(q & Q & Ordered).
rewrite Ptr in Q;injection Q as <-.
exists p,last,nib;split;[exact Ordered|];rewrite G;split;[exact Nib|split;[exact Lo|split;[exact Sp|split;[exact Room|]]]];split;[exact From|split].
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),(f_equal (@globals 64 F)Frame:globals last=globals v);exact Ptr. }
intros q probe Visit Kept;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(prefix_lookup_from_word v probe p hi Al Fit (path_code _ _ (proj1 M) _ _ Visit));[| | |exact Bytes|exact Flag].
- rewrite D,(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Visit);reflexivity.
- rewrite B,(QHL.reached_byte_order _ _ _ _ At),(QHL.reached_byte_order _ _ _ _ Visit);reflexivity.
- rewrite Kept;exact(f_equal(fun z:state 64 F=>memory z p)Frame).
Qed.


Corollary actual_allocated_system_lookup_word {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->
has_word s(strlit "target")ptr ->
exists last nib, (forall hdr,descriptor_order start hdr ptr) /\ FLOOKUP(globals last)nibble_key=Some(ValWord nib) /\ w2n nib+64<=w2n ptr /\ w2n sponge_frontier<=w2n ptr /\ allocated_through(w2n ptr+24)(globals last) /\ reached post_fork last sys s /\
forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory last ptr ->installed_index_miss probe ptr.
Proof.
intros M Base Site Target;destruct(system_target_origin start s ptr (proj1 M) Site Target)as(k & Member & Global).
destruct(allocated_system_lookup_word start s k M Base Site Member)as(p & last & nib & Ordered & Nib & Lo & Sp & Room & Path & Ptr & Read).
rewrite Global in Ptr;injection Ptr as <-;exists last,nib;auto 10.
Qed.
End Q4G.

Module QcMs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QU Qbs QmX Qah ProtectedGlobal QmV Qew Qns QbFH Q2d QHL.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb8Q Qfv QaN Qbov Qa1A Qap Qcb QaB4.
Import Qab Qak QciD QciE Qb8P QciF QciG Qahc Qad1 Qlm Qkt Qae.
Import SourceSemantics.
Import Qad QciH Qb8R QaSv QbJZ QbxH QbJ3 QHL Q9e.
Import QdbL QcJ Q4G.
Theorem system_operand_workspace_order {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys s ->has_word s(strlit "target")ptr ->
w2n sponge_frontier<=w2n ptr /\(forall hdr,descriptor_order start hdr ptr) /\
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n ptr).
Proof.
intros M Base Site Target;destruct(actual_allocated_system_lookup_word start s ptr M Base Site Target)as(last & nib & Ordered & _ & _ & Sp & _).
split;[exact Sp|split;[exact Ordered|]].
destruct(system_target_origin start s ptr (proj1 M) Site Target)as(key & K & Global).
destruct(reached_system_fork_frame start s (proj1 M) Site)as(u & v & rv & post & At & Run & Visit & Frame & From & Cl).
destruct(returned_fork_target_hash_order start u v key rv K M Base At Run)as(q & Q & Order).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),(f_equal (@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as <-;exact Order.
Qed.
End QcMs.

Module QdbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import Qaif Qahc QgV QcU Qlm.
Import Qad1 Qata.
Import QcJ Qbjs QasE.
Theorem fork_target_length_workspace {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->
fork_target_mark p=true ->reached QG.entry_call s p u ->length_workspace u.
Proof.
intros M Base Initial Mark Path;assert(Early:forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity);destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_target_nibble first_initializer _ entry u p Mark Early C eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(before_target_nibble sha_start _ a u p Mark Early Ca eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(before_target_nibble sponge_start _ b u p Mark Early Cb eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(before_target_nibble ssz_start after_ssz_startup c u p Mark Early Cc eq_refl eq_refl T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & _ & _ & _ & Ex & NoInit & Marks & Pure);destruct length_path_checks as(Pre & Post & PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:length_workspace c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_length_workspace (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+32) Cz _ fork_target_mark ltac:(vm_compute;reflexivity) Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End QdbM.

Module QdbN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QaN Qhn ProtectedGlobal QdS Qtl.
Import Qab Qaa QbxW QaWa Qq4 Qce QgZ QbU QaB4 Qav QhL Qem.
Import Qns Qbjs QbKC Qcb Qap QaW.
Import alignment.
Import QdbM QasE Qad1.
Definition target_ssz_check k:=keeps_key(strlit "ssz_len_chunk")after_ssz_calls(Seq(allocate_global_bytes k 24)(target_suffix k)).
Example target_ssz_checks:forallb target_ssz_check system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returned_fork_target_length_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr scratch,FLOOKUP(globals t)key=Some(ValWord ptr) /\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_length_workspace start u _ M B Zero Chosen Reach)as(scratch & Word & hs & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp,scratch;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[|exact Bound]].
destruct length_path_checks as(_ & ClosedSSZ & _).
pose proof((proj1(forallb_forall _ _))target_ssz_checks key Member)as Q.
rewrite(run_keeps_key _ _ ClosedSSZ (_,u) (proj1 Mu) Q _ _ Body);exact Word.
Qed.
End QdbN.

Module QdbO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QU Qbs QmX Qah ProtectedGlobal QmV Qew Qns QbFH Q2d QHL.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb8Q Qfv QaN Qbov Qa1A Qap Qcb QaB4.
Import Qab Qak QciD QciE Qb8P QciF QciG Qahc Qad1 Qlm Qkt Qae.
Import SourceSemantics.
Import QdbN QasE Qata Qad QciH Qb8R QaSv QbJZ QbxH QbJ3 QHL Q9e.
Theorem system_request_decoder_target input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->has_word s(strlit "target")ptr ->
exists d c base scratch, reached QG.entry_call start input_call d /\evaluate(input_call,d)=(None,c) /\
reached after_decode c sys s /\heap_ptr_at d base /\w2n scratch+64<=w2n ptr /\w2n ptr+8<=w2n base /\
(exists buf,FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) /\w2n buf+32<=w2n ptr) /\request_decoder_word_view input start c base scratch ptr (memory d ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory d ptr ->installed_index_miss probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(system_target_origin start s ptr (proj1 M) Site Target)as(key & K & Global).
destruct(reached_system_fork_frame start s (proj1 M) Site)as(u & v & rv & last & At & Run & Visit & Frame & From & Cl).
pose proof(f_equal (@globals 64 _) Frame:globals last=globals v)as G.
pose proof(path_mapped _ _ _ _ M Visit)as Ml.
destruct(post_fork_crosses_decoder _ post_fork last last s sys Ml (reached_root _ _) From eq_refl)as(d & c & To & Dec & Rest).
pose proof(reached_trans _ _ _ _ _ _ Visit To)as Rd.
destruct(returned_target_prefix start u v key rv K M Base At Run)as(p & hi & Ptr & Al & Fit & Bytes & Flag).
assert(P:p=ptr).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),G,Ptr in Global;now injection Global. }
subst p;destruct(returned_fork_target start u v key rv K M Base At Run)as(q & Q & _ & Floor);rewrite Ptr in Q;injection Q as <-.
destruct(returned_fork_target_ssz_order start u v key rv K M Base (initial_ssz_offset_literal _ _ D) At Run)as(q & scratch & Q & S & Low);rewrite Ptr in Q;injection Q as <-.
assert(Fl:allocated_through(w2n ptr+8)(globals last))by(rewrite G;destruct Floor as(hp & H & L & F);exists hp;split;[exact H|lia]).
destruct(post_fork_input_word last d ptr Cl Fl To)as(Md & hp & Hp & Bnd & _).
destruct workspace_path_checks as(_ & _ & Closed & _).
assert(Sd:FLOOKUP(globals d)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite(proj2(reached_keeps_key _ _ Closed post_fork last input_call d Cl ltac:(vm_compute;reflexivity) To)),G;exact S).
pose proof(installed_decoder_word_bytes input ctxt s0 k d c hp scratch ptr D Rd Dec Hp Sd ltac:(lia) Bnd)as WB.
destruct(decoded_request_word_view input start c hp scratch ptr (memory d ptr) M ltac:(lia) Bnd WB)as(_ & View).
destruct(returned_fork_target_length_order start u v key rv K M Base (initial_length_chunk _ _ D) At Run)as(q & buf & Q & Buf & Bounds);rewrite Ptr in Q;injection Q as <-.
destruct length_path_checks as(_ & KeepBuf & _).
assert(Dbuf:FLOOKUP(globals d)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(proj2(reached_keeps_key _ _ KeepBuf post_fork last input_call d Cl ltac:(vm_compute;reflexivity) To)),G;exact Buf).
assert(Cbuf:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf))by(rewrite(run_keeps_key _ _ KeepBuf (input_call,d) (proj1(path_mapped _ _ _ _ M Rd)) eq_refl _ _ Dec);exact Dbuf).
exists d,c,hp,scratch;split;[exact Rd|split;[exact Dec|split;[exact Rest|split;[exact Hp|split;[exact Low|split;[exact Bnd|split;[exists buf;auto|split;[exact View|]]]]]]]].
intros q probe Reach Keep;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(prefix_lookup_from_word v probe ptr hi Al Fit (path_code _ _ (proj1 M) _ _ Reach));[| | |exact Bytes|exact Flag].
- rewrite Dom,(reached_domain _ _ _ _ At),(reached_domain _ _ _ _ Reach);reflexivity.
- rewrite Endian,(QHL.reached_byte_order _ _ _ _ At),(QHL.reached_byte_order _ _ _ _ Reach);reflexivity.
- rewrite Keep,Md;exact(f_equal(fun z:state 64 _=>memory z ptr)Frame).
Qed.
End QdbO.

Module QdbP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q9q Q6r QQM Qhf QgY.
Import Q4C.
Definition protects_older_payload_word keys(p:prog 64):=forall F(s t:state 64 F) pl scratch addr,
mapped s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr<=w2n pl ->w2n pl+136<dimword 64 ->width_slots s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t addr=memory s addr.
Lemma payload_protects_upper keys off e:0<off<136 ->protects_older_payload_word keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
eapply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ Pl));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->protects_older_payload_word keys(panLang.Store(offset_destination off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch addr M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Words k InK v V) as(w & ->).
assert(D:eval s(offset_destination off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold offset_destination;destruct(N.eqb_spec off 0) as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn [eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(store_scalar_other _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only (arithmetic_reader 5) p=true ->protects_older_payload_word keys p.
Proof. intros H F s t pl scratch addr M _ _ _ _ _ E;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) p H s t None(proj1 M)E) as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs addr)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaM.framed k x=true) ->protects_older_payload_word keys x ->protects_older_payload_word keys y ->protects_older_payload_word keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch addr M P Sc Before Fit W E;destruct(seq_done _ _ _ _ E) as(u & H & T).
destruct(X F s u pl scratch addr M P Sc Before Fit W H) as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k) by(intro k;exact(QaM.framed_sound k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact P).
assert(Wu:width_slots u keys) by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch addr (mapped_preserved _ _ _ _ H M) Pu ltac:(rewrite G;exact Sc) Before Fit Wu T) as(Gt & M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->protects_older_payload_word(k::keys)body ->
protects_older_payload_word keys(Dec k sh (Op op args)body).
Proof.
intros Diff Inner F s t pl scratch addr M P Sc Below Fit W E;destruct(normal_decl _ _ _ _ _ _ E) as(v & u & Ev & Body & ->).
destruct(op_returns_word s op args v Ev) as(w & ->).
assert(Wb:width_slots (set_var k(ValWord w)s)(k::keys)).
{ intros nm [<-|InK] v V;cbn [locals set_var set_locals] in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k)) in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm)) as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F (set_var k (ValWord w)s) u pl scratch addr M (bind_other _ _ _ _ _ Diff P) Sc Below Fit Wb Body).
Qed.
Theorem older_word_to_payload_split:protects_older_payload_word [] raw_to_split.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|
apply payload_protects_upper;lia|
apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|
apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|
apply payload_readonly;vm_compute;reflexivity].
Qed.
End QdbP.

Module QdbQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q9q Q6r QQM Qhf QgY.
Import Q7O.
Definition older_payload_stores(p:prog 64):=forall F(s t:state 64 F)pl addr ret,mapped s ->has_word s(strlit "pl")pl -> w2n addr<=w2n pl ->
w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Lemma payload_return_base:older_payload_stores(panLang.Return(loc "pl")).
Proof. intros F s t pl addr ret M P Below Fit E;pose proof(returned_expression _ _ _ _ E) as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret) in V;rewrite P in V;injection V as <-;apply return_local_state in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl addr:mapped s ->has_word s(strlit "pl")pl -> w2n addr<=w2n pl ->0<off<136 ->w2n pl+136<dimword 64 ->
evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->has_word t(strlit "pl")pl /\memory t addr=memory s addr.
Proof.
intros M P Below O Fit Put;split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact P|].
apply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ P));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->older_payload_stores p ->
older_payload_stores(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl addr ret M P Below Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & End).
destruct(payload_upper_step off e s u pl addr M P Below Off Fit Put) as(Pu & W).
destruct(Tail F u t pl addr ret (mapped_preserved _ _ _ _ Put M) Pu Below Fit End);split;congruence.
Qed.
Example installed_payload_upper:older_payload_stores after_fixed_count.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Lemma older_word_after_split:older_payload_stores payload_after_split.
Proof.
intros F s t pl addr ret M P Below Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Rest);destruct(return_after_store _ _ _ _ _ _ Rest) as(v & Put2 & Bind).
destruct(payload_upper_step 32 _ s u pl addr M P Below ltac:(lia) Fit Put) as(Pu & Wu);pose proof(mapped_preserved _ _ _ _ Put M) as Mu.
destruct(payload_upper_step 40 _ u v pl addr Mu Pu Below ltac:(lia) Fit Put2) as(Pv & Wv);pose proof(mapped_preserved _ _ _ _ Put2 Mu) as Mv.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e) as[x|] eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) (proj1 Mv) eq_refl ltac:(discriminate) Body) as MG end.
set(bound:=set_var (strlit "nwd") val (set_locals(locals v) z)).
change(evaluate(after_fixed_count,bound)=(Some(panSem.Return ret),last)) in Tail.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ Body Mv).
assert(Pb:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl addr ret Mb Pb Below Fit Tail) as(Eq & W).
split;[exact Eq|change(memory last addr=memory s addr);rewrite W;change(memory z addr=memory s addr);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End QdbQ.

Module QdbR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import Q6r QQM Qhf QgY.
Import Q4C Q7O Q9q.
Import QdbP QdbQ QaXy.
Theorem payload_keeps_older_word {F}(start s t:state 64 F) pl scratch hp addr ret:mapped start ->
reached QG.entry_call start after_raw_install s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr<=w2n pl ->heap_ptr_at s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(after_raw_install,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(checked_prefix_path _ _ _ _ payload_split_point _ _ _ _ _ Site E) as(b & last & Path & R & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(older_word_to_payload_split F s pre pl scratch addr Ms Pl Sc Below Small ltac:(intros k Bad;contradiction) Cut) as(G & W).
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl;change(memory pre=memory b) in Mem;change(globals pre=globals b) in Gl.
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-Gl,G;exact H).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R) as Mb.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R Run) as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Mb) in Look;pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(installed_split_prefix start st z val hp M Mb Visit Hb ltac:(lia) Call addr ltac:(lia)) as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pb]);destruct(older_word_after_split F bound last2 pl addr ret (path_mapped _ _ _ _ M Rc) P ltac:(lia) Small Body) as(Out & End) end.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D) as Dt;change(memory t=memory last2) in Dt;rewrite Dt;rewrite End;change(memory z addr=memory s addr);rewrite Keep;change(memory b addr=memory s addr);rewrite <-Mem;exact W].
Qed.
End QdbR.

Module QdbS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import QQM Qhf QgY.
Import QaXy Q6r Q9q.
Import Qoo QY QHL Qcur.
Import GasLimit.
Import QdbR.
Theorem returned_payload_older_word {F}(start s t:state 64 F) raw pl scratch addr ret:mapped start ->reached QG.entry_call start (function_body guestFn_decode_payload) s ->
has_word s(strlit "p")raw ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->w2n addr+8<=w2n pl ->w2n pl<=w2n heap_limit ->
evaluate(function_body guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t addr=memory s addr.
Proof.
intros M Site P Hp Sc Below Gap Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
set(tail:=match function_body guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq payload_length_gate tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence payload_length_gate tail s t ret eq_refl E) as(a & Gate & Rest).
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) payload_length_gate eq_refl s a _ (proj1 Ms) Gate) as Data.
assert(Sa:reached QG.entry_call start tail a) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Sa Rest) as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(mapped_preserved _ _ _ _ Gate Ms) as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n2w 136) val (proj1 Ma) eq_refl Alloc) as(h & Ptr & Room & Lim & -> & Mem & G) end.
change(heap_ptr_at a h) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(heap_next pl(n2w 136))) in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st) in Stores,Bound end.
assert(Pl:has_word b(strlit "pl")pl) by apply bind_same.
assert(Raw:has_word b(strlit "p")raw) by(apply bind_other;[discriminate|change(has_word a(strlit "p")raw);unfold has_word;rewrite(QaM.framed_sound (strlit "p") payload_length_gate eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(return_after_store _ _ _ _ _ _ Stores) as(u & Put & End).
pose proof(increment_eval b (strlit "pl") pl (n2w 0) Pl) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word b u _ (loc "p") pl raw Dest Raw Put) as(_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G2).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))) by(rewrite G2;change(globals b) with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136))));rewrite (f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start after_raw_install u) by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ M Su).
assert(Ru:has_word u(strlit "p")raw) by(unfold has_word;rewrite L;exact Raw).
assert(Old:memory u addr=memory s addr).
{ rewrite Other by(intro Eq;subst;lia);change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun m=>m addr)(f_equal fst Data:memory a=memory s)). }
destruct(payload_keeps_older_word start u end_ pl scratch (heap_next pl(n2w 136)) addr ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc) ltac:(lia) ltac:(unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity) Room Lim End)as(Rv & W).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),alloc_lookup_fields in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|exact(eq_trans W Old)].
Qed.
End QdbS.

Module QdbT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgY QaI Qcy QaC Qba QaM Qhf Qaj Q7O QaVe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBA QQM Qa3X QaYV.
Import QaT Qau Qco.
Import QaEd QaC9 Qgu QawA Q3c.
Import Q6r Qboo QaI7 QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qato QSb QiY QaXy QG.
Import lemmas.
Import QbxR.
Import QbJ8 QeC.
Import QbUt QbUu Qadm QAw QbJX Qab QaW Qah ProtectedGlobal.
Import GasLimit.
Import Qb0w QcLN Qbe2 Qbe3 QbJX Qoo QY.
Import QdbS.
Theorem binding_preserves_older_word {F}(start s t:state 64 F) si pl scratch raw n addr ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n addr ->w2n addr+8<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->

extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros M Site Si H Sc Low Old Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(returned_payload_older_word start entry z raw pl scratch addr val M Visit eq_refl H Sc ltac:(lia) ltac:(lia) Hi Call) as(_ & Written).
destruct(installed_payload_hash_layout start entry z pl (before_payload pl) scratch raw n val M Ms Visit H Hi ltac:(lia) Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
assert(Ru:reached QG.entry_call start input_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:has_word u(strlit "si")si) by(unfold has_word;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sz).
assert(Hu:heap_ptr_at u hp) by(unfold heap_ptr_at;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout)) as PlRoom.
assert(Frame:memory last addr=memory u addr).
{ apply(input_fields_frame F start u last si addr scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|left;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last addr=memory s addr);rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End QdbT.

Module QdbU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat QaNK Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qow Qoo Qaj QlF QaC.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbxH Qak Qlm Qxl.
Import QHL QbOw QlN QbJZ Qb7P QaSv QaI Qae.
Import QbJ3 Qcuq Qadm QaL Q78 Qaj Qb7 QaiR QgY QaNK Qaf Qa5 Qab.
Local Opaque guestAst evaluate_decls.

Import QcLO Qcid.
Import QdbT Qb8R.
Theorem request_decoder_preserves_older_word input start final base scratch addr cell:
mapped start ->request_decoder_word_view input start final base scratch addr cell ->w2n scratch+40<=w2n addr ->w2n addr+8<=w2n base ->w2n base<=w2n heap_limit ->
memory final addr=cell.
Proof.
intros M (s & t & len & ret & Incoming & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes) Low Old BaseHi.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *.
set(np:=(base+n2w 18)%w) in *;set(pl:=heap_next si(n2w 96)) in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site Run) as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(op_returns_word _ _ _ _ V0) as(lo & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(op_returns_word _ _ _ _ V1) as(vh & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(C:mapped b) by exact(path_mapped _ _ _ _ M R2).
assert(L:has_word b(strlit "o_pl")lo) by(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(V:has_word b(strlit "o_vh")vh) by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Q:has_word b(strlit "nlen")len) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64) by(pose proof(w2n_lt pl);lia).
destruct(checked_request_frame start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply bind_same) Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ R2 E2) as(after & last & Path & _ & _ & _).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & _).
destruct(checked_request_payload b pre scratch lo vh rq len np si (proj1 C) Sc L V ltac:(apply bind_same) Q ltac:(lia) Room Cut) as(-> & Sl).
assert(Len44:44<=w2n len) by(change(w2n(n2w 44:word 64)) with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw) by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w) in *.
assert(Args:extra.OPT_MMAP(eval c)payload_args=Some[ValWord raw;ValWord n]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:has_word b(strlit "np")np) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44) by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44) by(rewrite <-Plus;apply frame_slot_offset;pose proof(w2n_lt si);lia).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;change(has_word b(strlit "si")si);unfold b;repeat(apply bind_other;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gc;exact Sc).
assert(Hc:heap_ptr_at c pl) by(unfold heap_ptr_at;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32) by(change(w2n pl<=2952790016) in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in BaseHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(binding_preserves_older_word start c t2 si pl scratch raw n addr ret M Rc Sic Hc ScC Low ltac:(lia) Sep Cap Size Args Ec)as W.
rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2),W,Keep by lia;exact Incoming.
Qed.
End QdbU.

Module QcMt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QU Qbs QmX Qah ProtectedGlobal QmV Qew Qns QbFH Q2d QHL.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb8Q Qfv QaN Qbov Qa1A Qap Qcb QaB4.
Import Qab Qak QciD QciE Qb8P QciF QciG Qahc Qad1 Qlm Qkt Qae.
Import SourceSemantics.
Import Qad QciH Qb8R QaSv QbJZ QbxH QbJ3 QHL Q9e.
Import QdbO QdbU QajQ.
Theorem decoded_system_operand input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->has_word s(strlit "target")ptr ->
exists d c base scratch,heap_ptr_at d base /\w2n ptr+8<=w2n base /\FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=w2n ptr /\reached QG.entry_call start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c sys s /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory c ptr ->installed_index_miss probe ptr).
Proof.
intros D start Site Target.
destruct(system_request_decoder_target input ctxt s0 k s ptr D Site Target)as(d & c & hp & scratch & Rd & Dec & Rest & H & Low & Before & (buf & Buf & Bound) & View & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(source_decoder_heap start d input_call M (declaration_base _ _ _ D) eq_refl Rd)as(h & Ptr & _ & Fit & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
pose proof(request_decoder_preserves_older_word input start c hp scratch ptr (memory d ptr) M View ltac:(lia) Before Fit)as Frame.
exists d,c,hp,buf;split;[exact H|split;[exact Before|split;[exact Buf|split;[exact Bound|]]]];split;[exact Rd|split;[exact Dec|split;[exact Rest|]]];intros q probe At Word;apply(Test q probe At);exact(eq_trans Word Frame).
Qed.
End QcMt.

Module QcMu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBt Qay Qaa Qlm Qab Qo7 Qbc Qbq.
Import QaKo QY Qci QJI Qc9.
Import QaLO Qad.
Import Qlx QcD QaC Qag Qbp QaM QQ QaI Quy.
Import Qaag Qcp QkP.
Import QpE Qau Qcc.
Import Qbom QiU QLF.
Import Qbq6.
Import Qa2G QgO Q13 QaER QaA QaT QayQ Qax Qat.
Import Parameters.
Import QbxI QZ.
Import QadT QbBq QbbA Qcy QeE QaA Qgt QaW ProtectedGlobal QaM Qau QyT Qab Qa1 Qao.
Import alignment.
Import Qbc6 QOz.
Import QbJY Qyi QdQ.
Import QbgX QaB Qag.
Import QbiW.
Import Qa7X QaLO Qcuo QZ QaN.
Import Qap Qie Qah QbU.
Local Opaque guestAst evaluate functions.
Import Qcup QhY Qbl6 Qbr Qa2M.
Import Qbox.
Theorem setup_header_older_words {F}(s u:state 64 F) p si pl high st pad out:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->has_word s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qa7X.attempt_validation s p u ->tail_marker p=true ->
exists v,reached QaLO.headers_after v p u /\mapped v /\database_workspace v high st pad out /\
has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M ((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out) Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P) in Ptr;injection Ptr as <-.
destruct(setup_passes_headers s u p si (proj1 M) Si Path Mark) as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:arena_pointers en hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
pose proof(fun a L R Top=>validated_headers_preserve_cell en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) As Ap L R Top Run) as Keep.
destruct(Keep si S B ltac:(lia)) as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(mapped_preserved _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart) in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _) headers_scratch_keys) as(Ks & Kp).
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ts & Tp).
split;[etransitivity;[exact(run_keeps_key _ _ Ts (_,en) (proj1 Me) Ks _ _ Run)|cbn [snd];rewrite G;exact St]|].
split;[etransitivity;[exact(run_keeps_key _ _ Tp (_,en) (proj1 Me) Kp _ _ Run)|cbn [snd];rewrite G;exact Pad]|].
etransitivity;[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me) eq_refl _ _ Run)|cbn [snd];rewrite G;exact Out]. }
split;[apply bind_other;[discriminate|exact Si]|];split;[apply bind_other;[discriminate|exact Pl]|].
intros a Lst Lpad High;destruct(Keep a ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QcMu.

Module QcMv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJY QaA3 QOo QaF QdG QanL QaIp Qhx.
Import QaYS.
Import Parameters SourceSemantics.
Import QdQ Qhm QQ Qq0 QtE Qd0 Qli QkS QTr QaB Qgu QrA QcG QaM QaZ.
Import QaO Qa9T QZ.
Import QaVi QbbB Qa9U QtW Qaf7 Qf4 Q4O.
Import Qbl0.
Import QY QJI Qci QJ QanL.
Import Qa2L.
Import alignment.
Import QbKa Qae Qad QaQA.
Import QbKb.
Import Q2r QbV Qax Qhn QjB QaN QdS QaW Qhm.
Import Qa2M.
Import QbKc QBt Qex Qbc Qay.
Import Qbr QaWk Qfl.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=guest_table ->tail_marker p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q (set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Import Qbha.
Theorem setup_database_pair_older_words {F}(s u:state 64 F)si n m low high st pad out p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 48=panSem.Word(n2w n) ->n<1073741824 ->gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
low<=w2n si ->w2n si+72<=high ->high<dimword 64 ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists z,reached code_database_tail z p u /\mapped z /\database_workspace z high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Bound Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u (strlit "nodedb") 40 _ p (proj1 M) Mark Path) as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x) in * end.
destruct(database_record_frame s t si 40 n low high st pad out (strlit "nodedb") pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Loc by discriminate;exact Si).
assert(Code:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Keep;[exact M0| |];rewrite frame_slot_offset by lia;lia. }
destruct(setup_database_binding b u (strlit "codedb") 56 _ p (proj1 Mb) Mark Rest) as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(database_record_frame b last si 56 m low high st pad out (strlit "codedb") q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End QcMv.

Module Qcu3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo.
Import QaWm.
Import Qkf QbuH QhN.
Theorem setup_operand_workspace input ctxt s0 k d c p u addr base buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
heap_ptr_at d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->
exists si pl fin key b,memory b addr=memory c addr /\w2n addr+16<=w2n si /\digit_workspace_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base0 & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
unfold heap_ptr_at in Hbase,Hp;rewrite Hbase in Hp;injection Hp as <-.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
pose proof Hbase as Hp;unfold heap_ptr_at in Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
rewrite Buf in Sc;injection Sc as <-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(w & Hd & _ & lim & Hlim & Fits).
unfold heap_ptr_at in Hw,Hd;rewrite Hw in Hd;injection Hd as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.
End Qcu3.

Module Qcu4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo.
Import QbFJ Qbox Qbl6 Qbrn Qbha Qboy QeG Qbb Qa2M.
Import QaWm Qkf QbUL.
Import Qaa QcMq QcMs QcMt QdV Qew QaV QcMu QcMv Qcu3 Q2d Qfv.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example decoded_path_to_initialized_tail:before_cut tail_marker system_body_marker safe_before_init after_decode=true /\guest_sites tail_marker after_decode=[initialized_attempt_tail].
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_system_operand input ctxt s0 k s ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->has_word s(strlit "target")ptr ->
exists u si pl (fin bs:word 64),reached QG.entry_call start initialized_attempt_tail u /\reached initialized_attempt_tail u sys s /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\
memory u si=Word pl /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\
allocated_through(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs /\(forall hdr,descriptor_order start hdr ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory u ptr ->installed_index_miss probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(system_operand_workspace_order start s ptr M (Qav.declaration_base _ _ _ D) Site Target)as(Sp & Ordered & HashOrder).
destruct(decoded_system_operand input ctxt s0 k s ptr D Site Target)as(d & c & base & buf & Hp & Before & Buf & Below & At & Run & AfterDecode & Test).
pose proof(mapped_preserved _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed & _ & Bad).
destruct decoded_path_to_initialized_tail as(Safe & Unique).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 Mc) Safe Bad AfterDecode)as(q & u & Mk & Suffix & From).
pose proof(reached_selected tail_marker after_decode c u q (proj1 Mc) Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(setup_operand_workspace input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)
as(si & pl & fin & key & b & Old & PtrSi & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_older_words v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia) ltac:(lia) B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_older_words db u si n m (w2n ptr) _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(reached_decoder_return start d c (proj1 M) At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(reached_trans _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End Qcu4.

Module Qcu5.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaUr QaY1 QbuJ Qek Qbb QaRw.
Import Qkf QcJ QaWm QbuN.
Import Qcu4 Q2d.
Theorem header_operand_inputs input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->
exists h hdr si pl key bs arr n,w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\(forall hdr,descriptor_order start hdr ptr) /\(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory h ptr ->installed_index_miss probe ptr) /\reached QG.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(initialized_system_operand input ctxt s0 k sys ptr D Root Target)as(st & si0 & pl0 & cap0 & bs0 & Reach & From & Si0 & Pl0 & _ & Sp & PtrSi & _ & _ & _ & _ & _ & Ordered & Test).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
unfold has_word in Si0;rewrite Si in Si0;injection Si0 as <-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold heap_ptr_at in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qcu5.

Module Qcu6.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qkf Qcie Qboz QaWm Qa2X.
Import QaON QeI Qaz.
Import Qcu5 Q2d.
Theorem returning_system_header_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached QG.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_operand_inputs input ctxt s0 k sys ptr D Root Target)
as(h & hp & si & pl & key & bs & arr & n & Sp & PtrSi & Ordered & Test & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).

destruct(reached_header_block_tables input ctxt s0 k h D Site)as(bs' & hp' & B' & H' & KeyEnd & Layout).
rewrite Bs in B';injection B' as <-;unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run end.
assert(At:reached QG.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(returning_header_pair input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) Sp ltac:(lia) (Ordered hp) Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(returning_payload_header_floor entry fin (w2n hp) ret (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) Run)|split;[exact(returning_validated_header_table input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+ change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,entry)(proj1 Mh) eq_refl _ _ Run);exact Bs.
+ intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End Qcu6.

Module Qcu7.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import QcuD Qkf QaWm.
Import Qcu6 Q2d.
Theorem system_validation_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out (si pl bs hp:word 64),guest_arenas out /\allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached QG.entry_call start validation_site out /\reached validation_site out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_header_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(out & si & pl & bs & hdr & Floor & Tab & At & End & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail out _ sys (proj1(path_mapped _ _ _ _ M At)) eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table_frame start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Tab Prior Saved Cut)
as(v & Visit & Rest & Av & Fv & Sv & Kv & Tv).
destruct(system_validation_table_frame start v sys hdr M Visit Rest Av Fv Tv)
as(last & Reach & Tail & Al & Fl & Sl & Kl & Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) validation_site last _ sys (proj1(path_mapped _ _ _ _ M Reach)) eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold has_word;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End Qcu7.

Module QdbV.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ QxL Qap QbU.
Import QgV QtF Qjl Qne.
Import QbBx.
Import QbOM Qad1.
Import Qb8r QhN QcT QamI.
Import Qbb.
Import Qbjs Qns.
Definition digit_init_call (f:funname):=bool_decide(f=strlit "u256_ws_init") || before_database_calls f.
Example workspace_excludes_system_target:
List.forallb(excluded_entry fork_target_mark digit_init_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_system_target_workspace {F} b(s u:state 64 F)p:code s=guest_table ->fork_target_mark p=true ->
reached(Seq workspace_start b)s p u ->exists t,evaluate(workspace_start,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ workspace_excludes_system_target workspace_start _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem fork_target_digit_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
fork_target_mark p=true ->reached QG.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;assert(Early:List.forallb(excluded_entry fork_target_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity). destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_target_nibble first_initializer _ entry u p Mark Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_target_nibble sha_start _ a u p Mark Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_target_nibble sponge_start _ b u p Mark Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_target_nibble mpt_ssz_start _ c u p Mark Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_target_nibble mpt_start _ d u p Mark Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_system_target_workspace _ e u p (proj1 Me) Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(mapped_preserved _ _ _ _ Init Me)as Mf.
refine(runtime_heap_floor after_workspace f (w2n ws+640)(proj1 Mf) _ fork_target_mark ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros z y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf) ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct z;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QdbV.

Module QcMw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmg Qcs Qn0 Qnq QaN Qhn ProtectedGlobal QdS Qtl.
Import Qab Qaa QbxW QaWa Qq4 Qce QgZ QbU QaB4 Qav QhL Qem.
Import Qns Qbjs QbKC Qcb Qap QaW.
Import alignment.
Import QcT QdbV QcJ Qfv.
Theorem returned_fork_target_digit_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\forall out,heap_ptr_at(startup_mpt_state start)out ->w2n out+640<=w2n ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
destruct(fork_target_digit_workspace start u _ M B Zero Chosen Reach)as(idx & Installed & _ & h & NH & Bound & _).
unfold heap_ptr_at in H;rewrite H in NH;injection NH as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|].
intros idx' Fetch;unfold heap_ptr_at in Installed,Fetch;rewrite Installed in Fetch;injection Fetch as <-;exact Bound.
Qed.
End QcMw.

Module QcMx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QU Qbs QmX Qah ProtectedGlobal QmV Qew Qns QbFH Q2d QHL.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb8Q Qfv QaN Qbov Qa1A Qap Qcb QaB4.
Import Qab Qak QciD QciE Qb8P QciF QciG Qahc Qad1 Qlm Qkt Qae.
Import SourceSemantics.
Import Qad QciH Qb8R QaSv QbJZ QbxH QbJ3 QHL Q9e.
Import QcMw QcT QcJ Q4G.
Theorem system_operand_digit_order {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->reached QG.entry_call start sys s ->has_word s(strlit "target")ptr ->
(forall out,heap_ptr_at(startup_mpt_state start)out ->w2n out+640<=w2n ptr).
Proof.
intros M Base Zero Site Target;destruct(system_target_origin start s ptr (proj1 M) Site Target)as(key & K & Global).
destruct(reached_system_fork_frame start s (proj1 M) Site)as(u & v & rv & post & At & Run & Visit & Frame & From & Cl).
destruct(returned_fork_target_digit_order start u v key rv K M Base Zero At Run)as(q & Q & Order).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),(f_equal (@globals 64 F)Frame:globals post=globals v),Q in Global;injection Global as <-;exact Order.
Qed.
End QcMx.

Module Qcu8.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import QhN QbBL QbuO QbuM Qkf.
Import QeI Qaz.
Import Qcu7 QcMx Q2d.
Theorem system_environment_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached QG.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_validation_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & (hp & fp & sp & P & O) & (floor & Heap & Low & High) & T & Visit & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & B & Test).
rewrite(proj1 P)in Heap;injection Heap as <-.
pose proof(system_operand_digit_order start sys ptr M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) Root Target) as Digit.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)
as(ws & HpW & W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
assert(Writes:header_digit_words en ws)by(exact(validator_division_frame start en ws M At W)).
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
destruct(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia) T Writes Body)as(_ & Tout).
exists (set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+ change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,en)(proj1 Ms) eq_refl _ _ Body);exact B.
+ intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qcu8.

Module Qb8S.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qax Qah.
Import QdS QkT Qhn.
Import Qci QbBL Qb02 Qek.
Import QeI Qaz.
Import Qcu8 Q2d.
Theorem system_execute_suffix_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached QG.entry_call start execute_suffix out /\reached execute_suffix out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_environment_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & (floor & Ptr & Low & High) & Table & Site & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & SlotCheck);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
split.
- apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qb8S.

Module QbPo.
Import QaY Qac Qba Qcy.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qcih QbBL Qci Qc9 QaB QaT QaWm QdY QbF QaRw QfM QaL QY.
Import extra.
Import Qb8S Q2d.
Theorem system_output_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached QG.entry_call start output_init out /\reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys /\
w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_execute_suffix_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & Floor & T & Visit & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with has_word ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:has_word entry(strlit "si")si)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start block_body entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p1 & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p2 & u2 & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?out _ _=>exists out,si,pl,bs,hdr end;split;[exact Floor|split;[exact T|split;[eapply reached_child;[eapply reached_child;[exact At|exact E1]|exact E2]|split;[exact R2|]]]].
split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bs|exact Test]]]]]].
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QbPo.

Module Qbyc.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import QbO3 QbBK QbF Qgj QFi Qdy Qai QsZ Qiy QlA Qih.
Import Qcii Qa6I QdY.
Import QJj Qdj Qawd QuZ QZ Qae Qal4 QaD.
Import alignment.
Import Qgv.


Import QeI Qaz.
Import QbPo Q2d.
Theorem system_cleared_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists t (hdr bo hp fp sp bs:word 64),reached QG.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\w2n ptr+16<=w2n bs /\w2n bs<=w2n hdr /\w2n sponge_frontier<=w2n ptr /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory t ptr ->installed_index_miss probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(system_output_operand input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)
as(s & si & pl & bs & hdr & Floor & T & At & R2 & Front & PtrSi & Gap & PlHi & Below & Bs & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
destruct(initialized_output_prefix_frame _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep) end.
eexists t,hdr,bo,_,fp,sp,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|].
split;[exact R4|split;[exact Bo|split;[exact Low|split;[exact Room|split;[exact Pa|split;[exact Oa|split;[exact Tab|split;[lia|split;[exact Below|split;[exact Front|]]]]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qbyc.

Module QGe.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFK QaV Qbq.
Section UniqueExecution.
Variable mark:prog 64->bool.
Variable outside:funname->bool.
Let off:=excludes_site mark outside.
Hypothesis closed:forallb(excluded_entry mark outside)(functions guestAst)=true.
Context {F:Type}.
Inductive focused(p:prog 64)(s:state 64 F):prog 64->state 64 F->Prop:=
| focus_here:focused p s p s
| focus_next q t r u:mark p=false ->single_choice mark outside p=true ->child_run p s q t ->off q=false ->focused q t r u ->focused p s r u.
Lemma focus_extend p s a x q t:focused p s a x ->mark a=false ->single_choice mark outside a=true ->child_run a x q t ->off q=false ->focused p s q t.
Proof. intro Path;induction Path;intros;[eapply focus_next;eauto;constructor|eapply focus_next;eauto]. Qed.
Lemma marked_focused root start p s:code start=guest_table ->
(forall q u,reached root start q u ->separated mark outside q=true) ->
reached root start p s ->off p=false ->focused root start p s.
Proof.
intros C Check At;induction At as[|a x q t Before IH Edge];intros Live;[constructor|].
pose proof(path_code _ _ C _ _ Before)as Cx.
assert(P:off a=false)by(destruct(off a)eqn:A;[assert(Dead:off q=true)by(exact(exclusion_step mark outside closed _ _ _ _ Cx Edge A));congruence|reflexivity]).
pose proof(Check _ _ Before)as Safe;unfold separated in Safe;destruct(mark a)eqn:Mark.
- assert(Dead:off q=true)by(exact(no_marked_child mark outside closed _ _ _ _ Cx Safe Edge));congruence.
- exact(focus_extend _ _ _ _ _ _ (IH P) Mark Safe Edge Live).
Qed.
Lemma focused_unique p s q t:focused p s q t ->mark q=true ->code s=guest_table ->
forall r u,focused p s r u ->mark r=true ->q=r /\t=u.
Proof.
intro A;induction A as[p s|p s a x q t M Choice Edge Live More IH];intros End C r u B Other;inversion B;subst;try solve[congruence|auto].
match goal with E:child_run p s ?b ?y, L:off ?b=false |- _=>
destruct(live_child_unique mark outside closed p s a x b y C Choice Edge E Live L)as[Eq St];subst end.
eapply IH;[exact End|exact(child_code _ _ _ _ C Edge)|eassumption|exact Other].
Qed.
Theorem unique_marked_state root (start:state 64 F) p s t:
code start=guest_table ->guest_sites(fun a=>negb(separated mark outside a))root=[] ->mark p=true ->
reached root start p s ->reached root start p t ->s=t.
Proof.
intros C Static Mark A B.
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(separated mark outside a)eqn:Q;[reflexivity|].
assert(Bad:negb(separated mark outside a)=true)by(now rewrite Q).
pose proof(reached_selected (fun z=>negb(separated mark outside z)) _ _ _ _ C V Bad)as In;rewrite Static in In;contradiction. }
assert(Live:off p=false)by(destruct p;cbn[off excludes_site];rewrite Mark;reflexivity).
exact(proj2(focused_unique _ _ _ _ (marked_focused _ _ _ _ C All A Live) Mark C _ _ (marked_focused _ _ _ _ C All B Live) Mark)).
Qed.
End UniqueExecution.
End QGe.

Module Qkv.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFK QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJK.
Theorem unique_beacon_call_state {F}(start s t:state 64 F):code start=guest_table ->
reached QG.entry_call start beacon_call_site s ->reached QG.entry_call start beacon_call_site t ->s=t.
Proof. intros C A B;destruct beacon_unique_check as[Closed Static];exact(unique_marked_state _ _ Closed QG.entry_call start beacon_call_site s t C Static eq_refl A B). Qed.
End Qkv.

Module QabE.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import QeI Qaz.
Import Qbyc Q2d.
Theorem system_beacon_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b,reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory b ptr ->installed_index_miss probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(system_cleared_operand input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)
as(s & hdr & bo & hp & fp & sp & bs & At & From & Bo & Low & Room & P & O & Tab & Before & Below & Front & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Kept))) H)as(Builder & lo & Limit & Pt & Bt & Kt) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of End with reached _ ?t _ _=>exists t end;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|split;[exact End|]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kt,Keep;try reflexivity;lia.
Qed.
End QabE.

Module Q1a.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import QeI Qaz.
Import Qbyc Q2d.
Import Qkv QabE QcV Qc4 Qac.
Theorem first_beacon_operand_frame input ctxt s0 k first lower ptr b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction) first ->
state_frame first=state_frame b ->has_word first(strlit "target")ptr ->lower<=clock first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory first ptr ->installed_index_miss probe ptr.
Proof.
intros D start At Hit Frame Target Cut Prior Saved.
destruct(system_beacon_operand input ctxt s0 k first lower ptr D (reached_trans _ _ _ _ _ _ At Hit) Target Cut Prior Saved)
as(other & Other & Rest & Word).
assert(other=b)by(exact(unique_beacon_call_state start other b (evaluate_decls_functions _ guestAst s0 D) Other At));subst other.
intros q probe Reach Eq;apply(Word q probe Reach);rewrite Eq;exact(f_equal(fun st:state 64 _=>memory st ptr)Frame).
Qed.
End Q1a.

Module Qcu9.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN Qbdl QdP QhT Qcb.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QAl QTV.

Import Qi8 QcN Qap.
Theorem system_marks_operand_word {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n target ->w2n target+8<=w2n owner ->memory done_ target=memory sys target.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.QqB.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 target Above Below);change(memory(state_frame second)target=memory sys target);rewrite Frame;change(memory after target=memory sys target).
rewrite(K1 target Above Below);change(memory(state_frame mark)target=memory sys target);rewrite E;exact(K0 target Above Below).
Qed.
End Qcu9.

Module Qcva.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqO QqB Qr2 Qb6 Qdi.
Import Qcu9.
Theorem returning_system_lookup_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.QqB.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st target=memory sys target)by(exact(system_marks_operand_word start sys mid mark after second st target lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (ex_intro _ result (conj Final Cont)))))))))).
Qed.
End Qcva.

Module Qa4c.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import Q4G Qhe Qnq Qa5.
Theorem active_block_lookup_operand input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
has_word sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(state_frame last)target=memory st target);now rewrite Eq.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Sys Target)as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_process_unchecked_system_transaction) sys after_block_read before Cs ltac:(vm_compute;reflexivity) AtW)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(witness_word_kept before done_ target rv (path_code _ _ (proj1 M) _ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia) N Nlo Sp U P Read ltac:(lia)). }
change(memory(state_frame last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(state_frame before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept (n2w 88)(w2n bs+80-88)target);[change(memory(state_frame en)target=memory st target);now rewrite Entry|left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qa4c.

Module QxT.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Theorem active_code_region_operand {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret (a:word 64):
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
withdrawal_block_regions bs pl rows n log bo arr builder tx base bytes ->contained_word base bytes a ->
(w2n a+8<=w2n buf \/ w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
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
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Keep).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a (or_introl Region) Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.

Theorem active_code_operand {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret (a:word 64):
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run Low High.
eapply(active_code_region_operand s t bs pl rows n bo arr tx log builder ret a M G Buf Lo Floor Run (n2w 88)(w2n bs+80-88)).
- unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n a+8<=w2n buf);lia.
Qed.
End QxT.

Module Qbjt.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqO QqB Qr2 Qb6 Qdi.
Import QYZ QYJ Qfy QsV.
Import Qcva Qa4c QxT Qcd.
Theorem returning_system_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder.
destruct(returning_system_lookup_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv target (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep target ltac:(lia));change(memory(state_frame result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(active_block_lookup_operand input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qbjt.

Module QaPD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj QhX Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import QaP Qn1 Qu1 QmX QmV Qns Qhk Qbq Qri Qai QbN QrJ Qaa Qab QbJ.
Theorem system_message_target_binding {F}(start last:state 64 F) msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_route last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->has_word last(strlit "target")ptr ->gas_cell last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_target_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End QaPD.

Module QagB.
Import Qaw Qxb Qbk.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 QmV QmX QCX Qbx.
Import QqB Qr2 Qb6 Qdi.
Import QYZ QYJ Qfy QsV.
Import QZx QqO QLs QGr QJT QKY Qvx Qcd QcU QcI.
Import Qa7.
Import Qbjt QadW QaPD Qc4 Qhk.
Theorem returning_system_wrapper_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(state_frame ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End QagB.

Module QajT.
Import Qxk.
Import Qaw Qbk.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqB Qr2 Qb6 Qdi.
Import QYZ QYJ Qfy QsV.
Import QZx QqO QLs QGr QJT QKY Qvx Qcd QcU QcI.
Import Qk3 QFk Q83 Q2e Qr5 QbA QmD QuB Qbh Qea.
Import Qa7.
Import QagB Qxk.
Import QrJ Qri.
Theorem returning_system_process_gas input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te before returned out tx log builder target,gas_cell en msg 40=Word(n2w 30000000) /\has_word sys(strlit "target")target /\memory en target=memory sys target /\gas_cell en msg 104=Word target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables en bs pl rows n bo arr tx log builder msg fence first) /\system_recipient_inputs en msg bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
exists entry,reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_wrapper_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper & last & msg & tx & log & builder & target & Target & OperandEq & To & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm).
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:gas_cell wrapper msg 40=Word(n2w 30000000)).
{ refine(proj2(local_system_message_funded start wrapper msg (proj1 M) Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(paired_earlier_constructors start lower M (declaration_base _ _ _ D) U P _ x (or_introl eq_refl) Rx ltac:(lia)). }
destruct(system_message_target start wrapper msg lower M (declaration_base _ _ _ D) Root U P ltac:(lia) Msg)as(ptr & Low & Region & Cell).
destruct(system_message_authorization input ctxt s0 k wrapper msg lower D Root U P ltac:(lia) Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:empty_message wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia) Msg B0)as Inputs.
destruct Inputs as(actual & Lower & UpperT & Cell24 & Cell32 & Cell104 & Cell136 & ZeroTail).
rewrite To in Cell24;injection Cell24 as <-.
assert(Inputs:system_recipient_inputs wrapper msg bs)by(exists target;auto 8).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity) L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:active_block_transaction_tables entry bs pl rows n bo arr tx log builder)by exact G.
destruct(active_wrapper_process entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(WarmE:active_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(frame_message_tables entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:system_recipient_inputs en msg bs)by(exact(system_recipient_inputs_frame entry en msg bs h stop Inputs Prefix (message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Room:w2n msg+176<=w2n h)by(exact(message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap & o & f & Heap & _ & _ & BFit & TFit & _);unfold heap_ptr_at in H0,Heap;rewrite H0 in Heap;injection Heap as <-.
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:gas_cell en msg 104=Word target).
{ unfold gas_cell;rewrite Keep;[exact Cell104|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]|];split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply bind_same|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End QajT.

Module Qb8T.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeP Qu0 QUl Qri Qai QbN Qax Qih Qv5 Qc7 QeA QRZ Qjn QbL QY Qbm Qcv Qyr QU QZ QaS Qbn QkN Qev.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qg8.
Import QasT QaK Qac QaDF Qao Qcy QgG.
Import QKw QaW Qag.
Theorem initialized_preparation_root_kind input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell s rec 16=panSem.Word(n2w 0).
Proof.
intros D start Site.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(preparation_open_field_path start s C Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as(prev & Cur).
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(frame_open_saved_link op z parent prev(n2w 0) msg ret (path_code _ _ C _ _ Open) Ev Cur K Arg Run)as(child & rec & Ret & Active & Current & A & B & Kind & Payload).
exists rec;change(FLOOKUP(globals(state_frame s))(strlit "cur_cont")=Some(ValWord rec) /\gas_cell(state_frame s)rec 16=panSem.Word(n2w 0));rewrite End;exact(conj Current Kind).
Qed.
End Qb8T.

Module Q7Q.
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
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QFZ Qi3.
Import Qzn QqD.
Import Qa3Q QJj.
Import QQ.
Import Qk1 QbJI QbL.
Import Qkc Qg8 QP5 QaW.
Import QbJJ QcY.
Import Qcit Qct QQh ProtectedGlobal QbE Qax.
Import Parameters.
Theorem frame_open_empty_buffer {F}(s t:state 64 F) parent kind msg ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\frame_record child /\gas_cell t child 32=panSem.Word(n2w 0) /\placed_frame_buffer t child.
Proof.
intros Map (h & fp & sp & (Hp & Fp & Sp) & _ & _ & Floor & Order & Roof & _) Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct(frame_new_buffer entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child & -> & Fr & Gap & B & L & Cap & Placed).
destruct(frame_new_publishes_logs entry u msg (ValWord child) Map eq_refl New)as(ch & Eq & Arena & _);injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 4) frame_open_tail _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(placed_frame_buffer z child);unfold placed_frame_buffer,load_table in *.
destruct Placed as(f & Low & Floor' & Len & Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem frame_open_buffer {F}(s t:state 64 F) parent kind msg ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\frame_record child /\placed_frame_buffer t child.
Proof.
intros M A E C K Msg Run;destruct(frame_open_empty_buffer s t parent kind msg ret M A E C K Msg Run)as(child & R & Ev & Fr & _ & Buf).
exists child;auto.
Qed.
End Q7Q.

Module Qb8U.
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
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QFZ Qi3.
Import Qzn QqD.
Import Qa3Q QJj.
Import QQ.
Import Qk1 QbJI QbL.
Import Qkc Qg8 QP5 QaW.
Import QbJJ QcY.
Import Qcit Qct QQh ProtectedGlobal QbE Qax.
Import Parameters.
Import Q7Q Qa5w.
Definition frame_memory_budget {F}(s:state 64 F) child:=
exists cur gas,gas_cell s child 32=panSem.Word cur /\gas_cell s child 64=panSem.Word gas /\
w2n cur mod 32=0 /\ memory_price_words(w2n cur/32)+w2n gas<=200000000.
End Qb8U.

Module Qb1h.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeP Qu0 QUl Qri Qai QbN Qax Qih Qv5 Qc7 QeA QRZ Qjn QbL QY Qbm Qcv Qyr QU QZ QaS Qbn QkN Qev.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qg8.
Import QasT QaK Qac QaDF Qao Qcy QgG.
Import Qi6 QdT QbE.
Import QKw Qb8T Qb8U Q7Q QRZ QoU Qv4 QbD QiW Qa5w.
Theorem initialized_preparation_meter input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists msg rec gas,memory s(msg+n2w 40)%w=panSem.Word gas /\gas_cell s child 112=panSem.Word msg /\singleton_root s child rec /\
gas_cell s child 32=panSem.Word(n2w 0) /\gas_cell s child 64=panSem.Word gas /\gas_cell s child 192=panSem.Word(n2w 0) /\
(w2n gas<=200000000 <->frame_memory_budget s child) /\
exists n,reflected_potential 1 s=Some n /\ w2n gas+1<=n<=w2n gas+2.
Proof.
intros D start U P At Time Active.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(preparation_open_field_path start s C At)as(en & z & msg & ret & Open & Msg & Kind & Arg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P At Time)as(m & Arg' & Ext);unfold has_word in Arg,Arg';rewrite Arg in Arg';injection Arg' as <-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(opening_uses_clock en z _ Run)as Tick.
destruct(opening_entry_arenas start en (lower+1) M B U P Open ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L;destruct(gas_cell en msg 40)as[g]eqn:G;destruct(gas_cell en msg 48)as[bank]eqn:Bank.
pose proof(returned_frame_open_length en z parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Len.
destruct(frame_open_disjoint_memory en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Len G Bank Run)as(f & _ & Ret & Ef & _ & Field & Gas & _).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "evm_empty") D Open ltac:(cbn;auto))as Empty.
destruct(opening_heap_frame en z parent(n2w 0)msg hp fp sp ret Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Len Ev Cur Kind Msg Run)as(_ & Keep & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Ef in Active;injection Active as Align;subst f.
destruct(frame_open_marks_and_spill en z parent(n2w 0)msg fp sp len g bank ret Me Empty Ev Cur Kind Msg Fp Sp Order (or_introl Gap) Room L Len G Bank Run)as(ch & Rc & _ & _ & _ & Spill).
rewrite Ret in Rc;injection Rc as <-.
assert(Arena:guest_arenas en)by(exists hp,fp,sp;repeat split;assumption).
destruct(frame_open_empty_buffer en z parent(n2w 0)msg ret Me Arena Ev Cur Kind Msg Run)as(ch & Rc & _ & _ & Zero & _);rewrite Ret in Rc;injection Rc as <-.
pose proof(f_equal (@memory _ _) End)as Mem;change(memory s=memory z)in Mem.
assert(Cells:gas_cell s child 32=panSem.Word(n2w 0) /\gas_cell s child 64=panSem.Word g /\gas_cell s child 192=panSem.Word(n2w 0)).
{ unfold gas_cell in *;rewrite Mem;auto. }
destruct(initialized_preparation_root_kind input ctxt s0 k s D At)as(rec & Cr & Tag).
assert(HG:globals s=globals z)by exact(f_equal (@globals _ _) End).
assert(E:active_child s child)by(unfold active_child;now rewrite HG).
exists msg,rec,g;split;[rewrite Mem,Keep;[exact G|rewrite frame_slot_offset by lia;lia]|split;[unfold gas_cell in *;now rewrite Mem|split;[exact(conj E(conj Cr Tag))|]]].
destruct Cells as(Z & R & S);split;[exact Z|split;[exact R|split;[exact S|split]]].
- split;[intro Cap;exists(n2w 0),g;exact(conj Z(conj R(conj eq_refl Cap)))|].
intros(cur & fuel & Hz & Hg & _ & Cap);rewrite Z in Hz;rewrite R in Hg;injection Hz as <-;injection Hg as <-;exact Cap.
- assert(Ch:spill_chain s child rec [(child,rec)])by(now constructor).
exists(chain_weight s [(child,rec)]);split.
+ unfold reflected_potential,active_pointer;unfold active_child in E;rewrite E,Cr;cbn [ValWord];rewrite(read_frames_complete _ _ _ _ Ch 1 ltac:(reflexivity));cbn [option_map];now rewrite metered_value_eq.
+ change(w2n g+1<=cell_nat s child 64+cell_nat s child 192+1+runnable_bit s child rec+0<=w2n g+2).
unfold cell_nat;rewrite R,S;change(w2n(n2w 0:word 64))with 0;unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
End Qb1h.

Module QOk.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFK QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJK.
Import Qd2 QaS.
Definition preparation_mark(p:prog 64):=match p with If _ (DecCall _ _ f [] _) _=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition above_system:=map strlit ["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition outside_preparation:=outside_names(map strlit ["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++above_system).
Definition preparation_conflict p:=negb(separated preparation_mark outside_preparation p).
Lemma unique_system_site {F} mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside_preparation)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside_preparation q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside_preparation q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_preparation q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside_preparation q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_preparation p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside_preparation Closed root sys p s
(marked_focused mark outside_preparation Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside_preparation Closed root sys p t C Safe B Live) Hit)).
Qed.
Example preparation_unique_tables:
forallb(excluded_entry preparation_mark outside_preparation)(functions guestAst)=true /\
forallb(excluded_entry preparation_conflict (outside_names above_system))(functions guestAst)=true /\
excludes_site preparation_conflict (outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_preparation {F}(sys s t:state 64 F):
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys preparation s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A & B & C);exact(unique_system_site preparation_mark preparation sys s t A B C eq_refl). Qed.
Import QgG.
Example prepared_unique_tables:
forallb(excluded_entry prepared_mark outside_preparation)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated prepared_mark outside_preparation q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated prepared_mark outside_preparation q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_prepared {F}(sys s t:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared s ->reached(function_body guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A & B & C);exact(unique_system_site prepared_mark prepared sys s t A B C eq_refl). Qed.
End QOk.

Module QaRz.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import QpP QoA.
Local Opaque evaluate.
Import Qck Qoe QaS Qco Qau QeW Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe QbS Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import asm.
Import panLang.
Import Qe0 QPf QKR.
Import Parameters.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QmH.
Import Qvn QF1 QGk Qn2.
Import QG5 QaaT QaG.
Import Qagx.
Import QaFp QaK QhP QhF QavS Qbz.
Import Qayc.

Import asm.
Import QEQ QbQ QaA.
Import panLang.
Import QNO QuI QQ5 Qhk.
Import QajS Qazt Qad Qcn Qae QaW Qab QGr Q0w Qaq.
Import Qalh Q4Q QabP Qjw Qai QQ Qat Q9E QhF QaY.

Import QaxN Qe0 QKR QtR QaC Qayc.
Import QaCD Qaqc QaE0.
Import QaVm.
Definition untouched_dispatch_slot j:=j<=272 /\ ~List.In j [48;56;80].
Lemma dispatch_slot_separated child msg j:handler_frame_cells child ->frame_record child ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
(forall i,List.In i [104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\
(forall i,List.In i [48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size (Fit & Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in *;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma dispatch_store_slot_leaf {F}(en:state 64 F)child msg j:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
forall initial p,dispatch_final_leaf p=true ->forall s r t,reached dispatch_body en p s ->tracked_word (child+n2w j)%w initial s ->
evaluate(p,s)=(r,t) ->tracked_word (child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s t r (path_code _ _ (proj1 M) _ _ At) Run) Before).
- destruct p;try discriminate Direct;destruct(dispatch_slot_separated child msg j Cells Fr Size Slot)as(Msg & Frame).
unfold tracked_word in *;rewrite(dispatch_exact_frame_store en s t child msg (child+n2w j)%w _ _ r M Ev Cells Link (fun i I _=>Msg i I) Frame At Direct Run);exact Before.
Qed.
Lemma final_dispatch_slot {F}(en s t:state 64 F)child msg rv j:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
dispatch_order en(child+n2w j)%w ->reached dispatch_body en after_delegation_test s ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->gas_cell t child j=gas_cell s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w j)%w(gas_cell s child j)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(dispatch_store_slot_leaf en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(bitmap_order_frames_cell en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma delegated_result_slot {F}(en s t:state 64 F)child msg j:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
reached dispatch_body en delegated_result_tail s ->evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t child j=gas_cell s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w j)%w(gas_cell s child j)) delegated_result_tail).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(dispatch_store_slot_leaf en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QaRz.

Module Qa1B.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn Qbl Qaxr QNO QajS QuI QgW QapF.
Import Qe0 QzF QZ Qbz QiI Qaq7 QWA Qaqc QaxN Qat1 Qahh Qca Qaq Qh0 QQ5 QEQ.
Import QaVl QaCD.
Import QhF Qyy QaK QaVm QaSD QaNS QER QIY Qa8.
Import QaRz.
Theorem delegation_guard_stack_field input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
List.In j [8;16;232] ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold untouched_dispatch_slot;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qa1B.

Module Qaau.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn Qbl Qaxr QNO QajS QuI QgW QapF.
Import Qe0 QzF QZ Qbz QiI Qaq7 QWA Qaqc QaxN Qat1 Qahh Qca Qaq Qh0 QQ5.
Import QaE0 QNA QIY QYs QGq Qxk QEQ Q2I Qcm QtR Qayc QpB QhF.
Import QaTw QaTx.
Import Qa1B.
Theorem system_dispatch_stack_word input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
List.In j [8;16;232] ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_stack_field input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor J OrdLink Handle R)as(_ & Held).
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qaau.

Module Qabt.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import QBb QfC Q2d ProtectedGlobal Qah QqP QaY3 QU Qab Qae Qad Qul Qaw Qaj QQ.
Import Parameters.

Import QdM Qjy Qvv QaK.
Import Qcu QgN Qco Qb7 Qbu QaS QaL QaA.
Import QN3 QOb Qd6 Qd2 ProtectedGlobal QgC Qah QnX QaF QaO QiJ.
Lemma normal_depth_scratch_order {F}(en z:state 64 F)v cap:
code en=guest_table ->scratch_order cap(globals en) ->evaluate(depth_prepare,en)=(Some(panSem.Return v),z) ->scratch_order cap(globals z).
Proof.
intros C Order Run.
assert(Marks:before_depth_marks en cap 0)by(intros st sh tail R _;exact(depth_reached_order en st cap _ C Order R eq_refl)).
exact(depth_post en cap 0 C Marks (depth_prepare,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I (N.le_0_l _) Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(checked_keys(strlit "frame_mem_ptr")))depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
End Qabt.

Module Qbds.
Import Qas.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QxT Qa4c Q8b Qbd.
Theorem dispatch_ext_code_operand input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
has_word sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:framed_table_word owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\memory result target=memory after target).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|change(memory(state_frame result)target=memory after target);now rewrite Hit].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
destruct(dispatch_block_lookup_words input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(state_frame result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(active_block_lookup_operand input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P (message_group_block_rows z bs pl rows n bo arr tx log builder msg fence first owns Cover G3) Floor K3 Low ltac:(lia) Read Time Target),(Wz target Obs).
change(memory(state_frame m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(state_frame ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv target (path_mapped _ _ _ _ M Root) (message_group_block_rows lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl) Buf (proj1 Order)(proj2 Order) Code ltac:(lia) ltac:(lia)).
pose proof Gr as(h2 & _o & _f & _w & H2 & _ & _ & Bf & Tf & Mf & Mt & End & _);unfold heap_ptr_at in H,H2;rewrite H in H2;injection H2 as <-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(state_frame mark)target=memory ex target);now rewrite Entry.
Qed.
End Qbds.

Module Q7w.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn Qbl Qaxr QNO QajS QuI QgW QapF.
Import Qe0 QzF QZ Qbz QiI Qaq7 QWA Qaqc QaxN Qat1 Qahh Qca Qaq Qh0 QQ5.
Import QaE0 QNA QIY QYs QGq Qxk QEQ Q2I Qcm QtR Qayc QpB QhF.
Import QaTw QaTx.
Import Qbds.
Theorem system_dispatch_startup_operand input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 112)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
has_word sys(strlit "target")operand ->gas_cell en msg 104=panSem.Word operand ->
gas_cell ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _ & Field104 & _);rewrite Field104 in Op;injection Op as <-;rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
pose proof(dispatch_ext_code_operand input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call Targ ltac:(unfold sourceBase in Low;lia) High)as Hold.
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_startup input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as[Disabled|Same].
all:change(gas_cell(state_frame ended)msg 168=panSem.Word(n2w 1) \/memory(state_frame ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+ change(memory(state_frame gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(state_frame ex)ptr=memory en ptr);now rewrite Frame,Eq.
+ pose proof G as(hp0 & o & f & w & _ & _ & Hi & Bf0 & Tf0 & Mf0 & Top0 & Hf & _);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro E;pose proof(f_equal (@w2n 64) E)as V;rewrite frame_slot_offset in V by(pose proof(w2n_lt hp);lia);lia.
+ intro E;pose proof(f_equal (@w2n 64) E)as V;rewrite frame_slot_offset in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q7w.

Module QaiX.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqB Qr2 Qb6 Qdi.
Import QYZ QYJ Qfy QsV.
Import QZx QqO QLs QGr QJT QKY Qvx Qcd QcU QcI.
Import Qk3 QFk Q83 Q2e Qr5 QbA QmD QuB Qbh Qea.
Import Qaaj Q0w QeA Qeq QoP QH5.
Import QYs QzF Qh0 Qd2 QGq Qe0 Qc7 Qbz.
Import QPI.
Import Q9L QiI QtC QrO Qca QhF Qa7.
Import QAh Qpj QgC Qbg QaW Qab QaK.
Import Q6e.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q7w.
Import Qaau Qabt QdM QN3 Qd6 Qah ProtectedGlobal.
End QaiX.

Module QbBQ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH5 QFk Qs6 Qbz Qca QkW QbG Qan QaK QTW Qco Qag QV7 QhP Qlu Qbf Qev Qeq Qd2 Qac QbS Qnh Qe0.
Import QMp QWY.
Import QNm QaJ Qbw QaD Qad Qax QJ0 Qpc QZ.
Import alignment.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3m QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGq Ql5 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOx Qac.
Import QQ5 Qo8 QuI Qbx QaZ Qae Qad QlC Qa8 QcP.
Import Q4F QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNO QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcn QgW Qaw QcO QaX QaR QbH Qam.
Import Qul Q3n Qaq.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(fee_for fee,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(returning_local_call s t None _ _ Charge)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names).
assert(Fee:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(charge_gas_frame (set_locals l(dec_clock s))done_ child rv Ev Call)as(G & Word).
split;[exact Names|split;[change(globals(state_frame t)=globals s);now rewrite Fr|intros a A B;change(memory(state_frame t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Import Qb0 Qf7 QafB Qd1 Qbi QbE.
Lemma paid_child_rows {F}(s t:state 64 F)child fee floor a b tab:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->child_access_rows s floor child a b ->
evaluate(fee_for fee,s)=(None,t) ->
child_access_rows t floor child a b /\locals t=locals s /\globals t=globals s /\leaf_table_slot t child 168 tab.
Proof.
intros M Fr Ev (D & Cell) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) E.
destruct(returning_delegation_fee s t child fee M Ev E)as(Names & Gl & W).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Keep:forall i,i=168 \/ i=176 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
assert(Row:forall r,truncate_row s floor r ->truncate_row t floor r).
{ intros r R;apply(truncate_row_segments s t floor r R Dom Byte).
pose proof(truncate_row_heap_limit s floor r R)as((Base & Width & Wide & Rep) & _).
intros base len addr Seg (Lo & Hi);pose proof(reusable_table_contents_segments s heap_limit _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & End).
pose proof(proj1 Fr)as Bound;change(w2n heap_limit<=w2n child)in Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia. }
split;[|split;[exact Names|split;[exact Gl|split;[now rewrite Dom|unfold gas_cell;rewrite Keep by auto;exact Cell]]]].
unfold child_access_rows,load_table in *;rewrite !Keep by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Row a Ra)(conj(Row b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbBQ.

Module Qbfi.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH5 QFk Qs6 Qbz Qca QkW QbG Qan QaK QTW Qco Qag QV7 QhP Qlu Qbf Qev Qeq Qd2 Qac QbS Qnh Qe0.
Import QMp QWY.
Import QNm QaJ Qbw QaD Qad Qax QJ0 Qpc QZ.
Import alignment.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3m QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGq Ql5 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOx Qac.
Import QQ5 Qo8 QuI Qbx QaZ Qae Qad QlC Qa8 QcP.
Import Q4F QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QNO QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qcn QgW Qaw QcO QaX QaR QbH Qam.
Import Qul Q3n.
Import QaMq Q4F QNO.
Import QbBQ Qf7 Qqf Qb0 Qh3 Qaq QbE.
End Qbfi.

Module QOE.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qf7 Qaq QZ QbE Qb0 Qd1 Qbi QaX.
Open Scope N_scope.
Lemma child_rows_heap_scratch_frame {F}(s t:state 64 F)hp child a b:
child_access_rows s hp child a b ->frame_record child ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->child_access_rows t hp child a b.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)(Low & End & _) Dom Byte Old High.
assert(P:forall r,truncate_row s hp r ->truncate_row t hp r).
{ intros r R;apply(truncate_row_segments s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg (Lo & Hi).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound);apply Old;lia. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra)(conj(P b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QOE.

Module Qbhh.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH5 QFk Qs6 Qbz Qca QkW QbG Qan QaK QTW Qco Qag QV7 QhP Qlu Qbf Qev Qeq Qd2 Qac QbS Qnh Qe0.
Import QMp QWY.
Import QNm QaJ Qbw QaD Qad Qax QJ0 Qpc QZ.
Import alignment.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3m QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGq Ql5 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOx Qac.
Import QQ5 Qo8 QuI Qbx QaZ Qae Qad QlC Qa8 QcP.
Import QaA8 QbBN Qbdn QpB Qp8 Qbrq Qbl Qcn.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F) k sh f args q err:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\state_frame t=state_frame last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & Site & End & Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(binding_exit_view _ _ _ _ _ _ _ _ _ R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & _ & Site & End & ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Import QNO Qb0 Qf7 Qd1 Qbi Qbfi Qaq QbE.
Import QapF QOE Qc6 QbBQ Qqf.
Lemma copied_child_rows {F}(s t:state 64 F)floor hp stop child a b:
child_access_rows s floor child a b ->w2n floor<=w2n hp ->frame_record child ->w2n hp+20<=w2n heap_limit ->
delegation_copy_observation s t hp stop ->memaddrs t=memaddrs s ->be t=be s ->child_access_rows t floor child a b.
Proof.
intros Rows Older Fr Room (_ & _ & W)Dom Byte.
apply(child_rows_heap_scratch_frame s t floor child a b Rows Fr Dom Byte).
- intros addr Low;apply W;left;lia.
- intros addr High;apply W;right;change(w2n hp+20<=scratchStart)in Room;lia.
Qed.
Lemma copied_child_links {F}(s t:state 64 F)msg child hp stop:
child_message_links s child msg ->frame_record child ->w2n msg+176<=w2n hp ->w2n hp+20<=w2n heap_limit ->
delegation_copy_observation s t hp stop ->child_message_links t child msg.
Proof.
intros(A & B)(Low & End & _) Msg Room (_ & _ & W);change(w2n child+280<=2965299200)in End;change(w2n hp+20<=scratchStart)in Room.
assert(C:forall i,i<=176 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i I;unfold load_table;f_equal;apply W;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply W;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold child_message_links;rewrite !C,!M by lia;exact(conj A B).
Qed.
End Qbhh.

Module Qbhi.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import QpP QoA.
Local Opaque evaluate.
Import Qck Qoe QaS Qco Qau QeW Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe QbS Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import asm.
Import panLang.
Import Qe0 QPf QKR.
Import Parameters.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QmH.
Import Qvn QF1 QGk Qn2.
Import QG5 QaaT QaG.
Import Qagx.
Import QaFp QaK QhP QhF QavS Qbz.
Import Qayc.

Import asm.
Import QEQ QbQ QaA.
Import panLang.
Import QNO QuI QQ5 Qhk.
Import QajS Qazt Qad Qcn Qae QaW Qab QGr Q0w Qaq.
Import Qalh Q4Q QabP Qjw Qai QQ Qat Q9E QhF QaY.
Import Qaqc.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start after_delegation_test s ->lower<=clock(snd(evaluate(after_delegation_test,s))) ->
w2n addr<scratchStart ->forall initial site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation after_delegation_test s (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_return_time _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(initialized_bitmap_arenas start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock u)) t x (proj1 Mu) Run). }
destruct(bitmap_call_length u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock u)) t len fp sp v (proj1 Mu) Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold tracked_word in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QOS QaRz QaH Qf7 Qc6.
Theorem finished_dispatch_tables_child_rows {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
(forall f,f=168 \/f=176 ->dispatch_order en(child+n2w f)%w) ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Rt R L Order.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof G as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(dispatch_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word addr (memory s addr)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame addr (memory s addr)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg addr _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower addr M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
- intros j J;apply(final_dispatch_slot en s t child msg rv j Me Ev Cells Fr Link);try assumption.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ split;[lia|cbn;lia].
+ exact(Order j J).
Qed.
End Qbhi.

Module Qbhj.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import QpP QoA.
Local Opaque evaluate.
Import Qck Qoe QaS Qco Qau QeW Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe QbS Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import asm.
Import panLang.
Import Qe0 QPf QKR.
Import Parameters.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QmH.
Import Qvn QF1 QGk Qn2.
Import QG5 QaaT QaG.
Import Qagx.
Import QaFp QaK QhP QhF QavS Qbz.
Import Qayc.

Import asm.
Import QEQ QbQ QaA.
Import panLang.
Import QNO QuI QQ5 Qhk.
Import QajS Qazt Qad Qcn Qae QaW Qab QGr Q0w Qaq.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
preserves_phrase dispatch_body en (tracked_word addr initial) delegated_result_tail.
Proof.
intros M Ev Cells V Away Below.
refine(invariant_check_sound _ _ _ (tracked_word_frame addr initial) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ (proj1 M) _ _ Visit) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QOS QaRz QaH Qf7 Qc6.
Theorem delegated_result_tables_child_rows {F}(en s t:state 64 F)child bs tx msg fence first owns pl rows n bo arr log builder floor a b:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros M Ev Cells Fr Link At Reg G Run Rt R L.
pose proof G as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(dispatch_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg addr (memory s addr) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
- intros j J;apply(delegated_result_slot en s t child msg j M Ev Cells Fr Link);try assumption.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ split;[lia|cbn;lia].
Qed.
End Qbhj.

Module Qbhk.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Local Opaque guestAst.
Import Qab Qc7 Qp9.
Import QfC Qk3 QH5 QFk Qs6 Qbz Qca QkW QbG Qan QaK QTW Qco Qag QV7 QhP Qlu Qbf Qev Qeq Qd2 Qac QbS Qnh Qe0.
Import QMp QWY.
Import QNm QaJ Qbw QaD Qad Qax QJ0 Qpc QZ.
Import alignment.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import lemmas.
Import asm.
Import panLang.
Import Q3m QiQ Qbn Qao Qbc Qay Qan Qc0.
Import QaT Qat QGq Ql5 Qhk.
Local Opaque guestAst guest_table evaluate.
Import Qfx.
Import QaL QOx Qac.
Import QQ5 Qo8 QuI Qbx QaZ Qae Qad QlC Qa8 QcP.
Import Q4F QaD Qcf QhI Qbp Qaj Qag.

Import Qeb QaJ Qb9 QmU Qi2 QaA QhG Qc0.
Import Qat1 QbKw Qyy.
Import Qcn QgW Qaw QcO QaX QaR QbH Qam.
Import Qul Q3n.
Import QaMq Q4F QNO.
Import QbBQ Qf7 Qqf Qb0 Qh3 Qaq QbE.
Theorem finished_warming_linked_tables {F}(copied last:state 64 F)child tab key bs tx msg fence first owns floor hp account storage:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
child_access_rows copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->heap_ptr_at copied hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+20<=w2n hp ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\(exists stop target,w2n floor<=w2n stop /\child_access_rows warmed stop child target storage) /\forall a,framed_table_word owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:heap_ptr_at mid hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
assert(Rm:child_access_rows mid floor child account storage).
{ destruct Rows as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
unfold child_access_rows;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(truncate_row_data copied mid floor account Mem Dom Byte Ra)(conj(truncate_row_data copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
destruct(paid_child_rows mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw & _).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid a X Y),Mem.
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_words paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
destruct(paid_child_rows mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp & _).
assert(Hp:heap_ptr_at paid hp)by(unfold heap_ptr_at;rewrite GpGl;exact Hm).
destruct(delegated_buffered_account paid warmed child tab key floor hp account storage (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_ & stop & target & Span & Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qbhk.

Module Qbhl.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import Qcn.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import Qf7 Qaq QbE.
Import Qc6.
Lemma charged_message_slots {F}(s t:state 64 F)bs tx msg fence first owns child:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->frame_record child ->
(forall a,framed_table_word owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a) ->
child_message_links s child msg ->
child_message_links t child msg /\ load_table(memory t)child 168=load_table(memory s)child 168.
Proof.
intros G Region Fr Keep (Ac & St).
pose proof G as(hp & old & fresh & warm & _ & _ & Lim & _ & _ & _ & MsgEnd & First & _).
destruct Fr as(Scratch & End & _);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off=168 \/off=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off O;unfold load_table;f_equal;apply Keep.
- right;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Keep.
- assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)).
- intro E;apply(f_equal w2n)in E;change(w2n heap_limit)with scratchStart in Lim;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);lia.
- intro E;apply(f_equal w2n)in E;change(w2n heap_limit)with scratchStart in Lim;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);lia. }
unfold child_message_links;rewrite !C,!M by lia;auto.
Qed.
End Qbhl.

Module QQB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Theorem linked_transaction_read_mark {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first row name key item hp:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->List.In row tx_rows ->leaf_table_slot s tx(record_offset row)(table_address item) ->
heap_ptr_at s hp ->truncate_row s hp item ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target) /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
destruct(runtime_supported_set en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key (n2w 1)ret
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Rel Me T Key V Body)
as(stop & target & Hp & Span & Addr & Size & Done & Tables' & Keep).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(truncate_row_frame fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(state_frame t)addr=memory(state_frame s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End QQB.

Module QWN.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qam Qbe Qb8 QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Lemma runtime_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf) 52 ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold segment_apart in Away;apply W;lia.
Qed.
End QWN.

Module Qsf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Qd1 QQB QWN.
Definition linked_code_cache {F}(s:state 64 F)(tx buf:word 64):=
exists hp item,heap_ptr_at s hp /\leaf_table_slot s tx 40(table_address item) /\truncate_row s hp item /\
table_bytes item=52 /\ w2n buf+59<=w2n(table_address item).
Lemma linked_cache_frame {F}(s t:state 64 F)tx buf:
linked_code_cache s tx buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
memory t=memory s ->linked_code_cache t tx buf.
Proof.
intros(hp & item & Ptr & (D & G) & Row & Size & Older) Gl Dom Byte Mem;exists hp,item.
split;[unfold heap_ptr_at;now rewrite Gl|split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Mem]|]].
exact(conj(truncate_row_data s t _ _ Mem Dom Byte Row)(conj Size Older)).
Qed.
Lemma linked_cache_key_copy {F}(s t:state 64 F)tx buf:
linked_code_cache s tx buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf)52 ->
linked_code_cache t tx buf.
Proof.
intros(hp & item & Ptr & (D & G) & Row & Size & Older) Floor Fit Gl Dom Byte W.
exists hp,item;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[now rewrite Dom|unfold gas_cell in *;rewrite W;[exact G|right;rewrite frame_slot_offset by lia;lia]].
- split;[|exact(conj Size Older)].
apply(truncate_row_segments s t hp item Row Dom Byte).
pose proof Row as((Base & Width & Stride & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _) & _).
destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
intros b n a [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] [Low Top];apply W;right;unfold array_capacity in *;nia.
Qed.
End Qsf.

Module QamZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Theorem account_set_keeps_code_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf hp r key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall q,truncate_row s hp q ->leaf_table_slot s tx 40(table_address q) ->apart_from(instance_segments q)r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros owns (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size & Low) Ptr Ready Outside Peers M T K V Run.
unfold heap_ptr_at in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(reusable_set_segment s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(setter_layout_globals s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L & N & End).
rewrite(W tx 72 _ L N End (proj1(apart_as_segments _ _)Outside tx 72 O));[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size Low)];apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(Peers q Row Slot)b len Seg) C).
Qed.
Theorem runtime_account_set_keeps_code_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf o row tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
List.In row(owner_rows o) ->record_key_size row=20 ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros Tables Cache Member Width Slot M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & target & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as ->.
assert(It:List.In target((old++fresh)++warm))by(rewrite ListEq;apply in_elt).
destruct(proj1 Group target It)as(Ready & Away).
apply(account_set_keeps_code_cache s t bs pl rows n bo arr tx log builder msg fence first buf hp target key value ret Tables Cache H Ready Away);try assumption.
intros q Row Qslot.
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh code_row Tx Mem)as(prefix & actual & suffix & Id & ((_ & Cell) & Sz & _)).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Id;apply in_elt).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));pose proof(proj2 Qslot)as S;change(gas_cell s tx 40=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Group target actual It Iq);intro Same.
pose proof(reusable_address_unique s hp hp target actual Ready (proj1(proj1 Group actual Iq))Same)as ->.
change(table_bytes actual=52)in Sz;lia.
Qed.
End QamZ.

Module Qy9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import QamZ.
Lemma linked_cache_state_frame {F}(s t:state 64 F)tx buf:
state_frame t=state_frame s ->linked_code_cache s tx buf ->linked_code_cache t tx buf.
Proof.
intros E C;exact(linked_cache_frame s t _ _ C (f_equal (@globals 64 F)E) (f_equal (@memaddrs 64 F)E) (f_equal (@be 64 F)E) (f_equal (@memory 64 F)E)).
Qed.
Theorem account_read_mark_keeps_code_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
List.In row tx_rows ->record_key_size row=20 ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->linked_code_cache t tx buf.
Proof.
intros G C Member Width M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(linked_cache_state_frame fin t _ _ Exit).
exact(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf transaction_fields row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(linked_cache_state_frame s en _ _ Entry C) Member Width SlotE Me T K V Body).
Qed.
Import Qa3 QjZ.
Theorem block_account_mark_keeps_code_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros G C M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Field:gas_cell en bs(record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(linked_cache_state_frame fin t _ _ Exit).
exact(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf block_fields row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(linked_cache_state_frame s en _ _ Entry C) Member eq_refl Field Me T K V Body).
Qed.
End Qy9.

Module Qgo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Qd1 QQB QWN.
Import Qsf.
Import Qy9.
Import Qa3 QjZ.
Definition linked_block_index {F}(s:state 64 F)bs:=
exists hp item,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address item) /\truncate_row s hp item /\table_bytes item=20.
Lemma block_index_frame {F}(s t:state 64 F)bs:state_frame t=state_frame s ->linked_block_index s bs ->linked_block_index t bs.
Proof.
intros E(hp & item & H & S & Row & Width);exists hp,item;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|].
split;[change(leaf_table_slot(state_frame t)bs 72(table_address item));now rewrite E|exact(conj(truncate_row_frame s t _ _ E Row)Width)].
Qed.
Theorem high_block_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->linked_block_index s bs ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\linked_block_index t bs.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size) High Fit M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(runtime_supported_set en fin bs pl rows n bo arr tx log builder msg fence first block_fields account_index_table item hp key (n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit ltac:(right;rewrite Size;auto) Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rt]|].
apply(block_index_frame fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(state_frame en)(bs+n2w 72)%w=Word(table_address item));rewrite Entry;exact Slot.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qgo.

Module QDC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Qd1 QQB QWN.
Import Qsf.
Import Qy9.
Definition linked_account_reads {F}(s:state 64 F)tx:=
exists hp item,heap_ptr_at s hp /\leaf_table_slot s tx 8(table_address item) /\truncate_row s hp item /\table_bytes item=20.
Lemma account_reads_frame {F}(s t:state 64 F)tx:state_frame t=state_frame s ->linked_account_reads s tx ->linked_account_reads t tx.
Proof.
intros E(hp & item & H & S & Row & Width);exists hp,item;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|].
split;[change(leaf_table_slot(state_frame t)tx 8(table_address item));now rewrite E|exact(conj(truncate_row_frame s t _ _ E Row)Width)].
Qed.
Theorem high_account_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->linked_account_reads s tx ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\linked_account_reads t tx.
Proof.
intros R Tables(hp & item & H & Slot & Row & Width) High Fit M Key Run.
destruct(linked_transaction_read_mark s t bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key item hp Tables (or_introl eq_refl) Slot H Row
ltac:(right;rewrite Width;auto) M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End QDC.

Module QhW.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panSem.
Import Qaw Qa3 QY Qh3 QDC Qgo QaD Qa2 Qac QbK Qbw QaH Qam Qar QaJ Qad Qbe QaR Qd1 Qb0.
Open Scope N_scope.

Definition read_indexes {F}(s:state 64 F)bs tx:=linked_account_reads s tx /\linked_block_index s bs.
Lemma read_indexes_state_frame {F}(s t:state 64 F)bs tx:state_frame t=state_frame s ->read_indexes s bs tx ->read_indexes t bs tx.
Proof. intros E(A & B);exact(conj(account_reads_frame s t _ E A)(block_index_frame s t _ E B)). Qed.
Lemma read_indexes_data {F}(s t:state 64 F)bs tx:
read_indexes s bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->read_indexes t bs tx.
Proof.
intros(A & B) G D End Mem.
assert(Carry:forall base off,(exists hp r,heap_ptr_at s hp /\leaf_table_slot s base off(table_address r) /\truncate_row s hp r /\table_bytes r=20) ->
exists hp r,heap_ptr_at t hp /\leaf_table_slot t base off(table_address r) /\truncate_row t hp r /\table_bytes r=20).
{ intros base off(hp & r & H & (Dom & Cell) & Row & Size);exists hp,r;split;[unfold heap_ptr_at;now rewrite G|].
split;[split;[now rewrite D|unfold gas_cell in *;now rewrite Mem]|exact(conj(truncate_row_data s t _ _ Mem D End Row) Size)]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Theorem read_indexes_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
gas_cell t tx 8=gas_cell s tx 8 ->gas_cell t bs 72=gas_cell s bs 72 ->
(forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->leaf_table_slot s base off(table_address q) ->
truncate_row s hp q ->apart_from owns q ->forall b n a,instance_segments q b n ->contained_word b n a ->memory t a=memory s a) ->
read_indexes t bs tx.
Proof.
intros owns(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds) (A & B) Ptr Next Grow Dom Byte TxC BsC Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Carry:forall base row rs items,
(base=bs /\record_offset row=72 \/base=tx /\record_offset row=8) ->
(forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)rs items ->List.In row rs ->
(exists h q,heap_ptr_at s h /\leaf_table_slot s base(record_offset row)(table_address q) /\truncate_row s h q /\table_bytes q=20) ->
exists h q,heap_ptr_at t h /\leaf_table_slot t base(record_offset row)(table_address q) /\truncate_row t h q /\table_bytes q=20).
{ intros base row rs items Which Side Bind Member (hq & q & P & S & R & Width).
unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
destruct(row_binding_member s base rs items row Bind Member)as(pre & actual & post & E & ((_ & Fld) & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite E;apply in_elt).
destruct(proj1 Group actual I)as(Ra & Away).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R) Ra);pose proof(proj2 S);congruence);subst actual.
exists stop,q;split;[exact Next|split].
- destruct S as(D & C);split;[now rewrite Dom|destruct Which as[(-> & Ofs)|(-> & Ofs)];rewrite Ofs in *;congruence].
- split;[apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t _ _ R Dom Byte);exact(Keep base _ q Which S R Away)|exact Width]. }
split.
- apply(Carry tx (Build_record_table 8 20 24 32) tx_rows fresh);[right;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact A].
- apply(Carry bs account_index_table (block_rows++[account_index_table]) old);[left;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact B].
Qed.
End QhW.

Module QO5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import QamZ.
Import Qh3.


Lemma linked_cache_older_words {F}(s t:state 64 F)hp stop tx buf:
linked_code_cache s tx buf ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->linked_code_cache t tx buf.
Proof.
intros(h & item & H & (D & G) & R & Width & Lo) Ptr New Grow End Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact G|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]].
- split;[|exact(conj Width Lo)];apply(widen_truncate_row t hp stop item Grow).
apply(truncate_row_segments s t hp item R Dom Byte);intros b len a Seg [L E].
pose proof R as((Base & Wi & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Roof);apply Keep;lia.
Qed.
End QO5.

Module QVn.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import Qcn.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import QIY Qc6 QqE Qf7 Qaq QbE Qg6 Qqf Qa38 QTD.
Lemma recipient_keeps_links {F}(s t dispatch:state 64 F)child msg:
frame_record child ->w2n msg+176<=dimword 64 ->
(forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w) ->
(forall addr,dispatch_recipient_word dispatch msg addr ->memory t addr=memory s addr) ->
child_message_links s child msg ->child_message_links t child msg.
Proof.
intros(Low & End & _) Room Ord W (Ac & St);change(w2n child+280<=2965299200)in End.
assert(C:forall f,f=168 \/f=176 ->load_table(memory t)child f=load_table(memory s)child f).
{ intros f Fld;unfold load_table;f_equal;apply W;right;split;[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia|exact(Ord _ Fld)]. }
assert(M:forall f,f+8<=176 ->load_table(memory t)msg f=load_table(memory s)msg f).
{ intros f Off;unfold load_table;f_equal;apply W;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
unfold child_message_links;rewrite !C,!M by (auto || lia);auto.
Qed.
Theorem dispatch_block_child_rows input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv child floor a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
child_access_rows st floor child a b ->child_message_links st child msg ->frame_record child ->
w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->(forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
exists hp,child_access_rows last hp child a b /\child_message_links last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(dispatch_block_lookup_words input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG & Changed).
pose proof G as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & _ & _ & MsgEnd & First & _).
assert(LinksT:child_message_links last child msg)by(apply(recipient_keeps_links st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia) Order Changed Links)).
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- exists floor;split;[exact(child_access_rows_frame st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(child_access_rows_frame st en _ _ _ _ Entry R)as Ren.
pose proof(child_message_links_frame st en _ _ (f_equal (@memory _ _)Entry)Links)as Le.
pose proof(owned_runtime_message en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(rebase_child_rows en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp & Ptr & Al & Hi & Reb).
pose proof(block_read_mark_child_rows en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
pose proof(message_slot_words en fin bs tx msg fence first owns child MarkG(Cover _ _ (or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(child_message_links_frame fin before _ _ (f_equal (@memory _ _)Next)Lf)as Lw.
pose proof(child_access_rows_frame fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(owned_runtime_message before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(rebase_child_rows before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next & Hn & An & Roof & Rn).
pose proof Gw as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ EntryD AtW))as End;rewrite Read in End;cbn[snd]in End.
pose proof(dispatch_witness_child_rows input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(child_access_rows_frame done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
End QVn.

Module QV9.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import Qcn.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import QIY Qc6 QqE Qf7 Qaq QbE Qg6 Qqf Qa38 QTD.
Lemma owned_transaction_mark_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns child floor a b row key name:
(forall base len,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->frame_record child ->child_access_rows s floor child a b ->child_message_links s child msg ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall c,query_words key(record_key_size row)c ->exists base len,owns base len /\contained_word base len c) ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\child_message_links t child msg /\exists hp,child_access_rows t hp child a b.
Proof.
intros Cover M G Fr R Links I K Fit Query Run.
destruct(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G I K Fit Query Run)as(Gt & W).
pose proof(owned_runtime_message s bs pl rows n bo arr tx log builder msg fence first owns G Cover)as Runtime.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime R (proj1 Links)(proj2 Links))as(hp & Ptr & Al & Limit & Rh).
split;[exact Gt|split;[exact(message_slot_words s t bs tx msg fence first owns child G(Cover _ _ (or_intror(conj eq_refl eq_refl)))Fr W Links)|]].
exists hp;exact(transaction_read_mark_child_rows s t bs pl rows n bo arr tx log builder msg fence first hp child a b row key name M Runtime Ptr Fr Rh(proj1 Links)(proj2 Links)I K Run).
Qed.
End QV9.

Module QVo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qaw Qa7.
Import Qcn.
Import Qyy Qam.
Definition message_external_word(msg a:word 64):=contained_word msg 176 a \/w2n heap_limit<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->framed_table_word owns a /\w2n tx<=w2n a.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & Top & First & _) Reg [Cell|High].
- destruct Cell as(L & E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Import Qf7 Qqf Qg6 QqE Qzw Qc6 QTD Qaq QbE Qbg.
Theorem code_return_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret floor child account storage:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
frame_record child ->child_access_rows s floor child account storage ->child_message_links s child msg ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,child_access_rows t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data) Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_message_same_data s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(child_message_links_frame s en child msg(f_equal fst Before)Links)as Le.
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
let Gentry:=fresh "Gentry" in pose proof(owned_runtime_message en bs pl rows n bo arr tx log builder msg fence first owns Ge0 Cover)as Gentry;
destruct(key_buffer_child_rows entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage (runtime_msg_state_frame en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Gentry)(child_access_rows_frame en entry _ _ _ _ eq_refl Re) Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as(Rz & Lz);
pose proof(owned_message_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0 (conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(owned_runtime_message u bs pl rows n bo arr tx log builder msg fence first owns Gz0 Cover)as Runtime.
pose proof(child_access_rows_frame z u _ _ _ _ eq_refl Rz)as Ru.
destruct(rebase_child_rows u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru (proj1 Lz)(proj2 Lz))as(h & H & Al & Lim & R).
pose proof(transaction_read_mark_child_rows u mid bs pl rows n bo arr tx log builder msg fence first h child account storage (Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz) ltac:(cbn;tauto) Key Write)as Rm.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QVo.

Module Q47.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Theorem transaction_read_mark_high {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Ready:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_high en fin hp item key (n2w 1) ret Ready Ptr Limit Me T Key V Body)as High.
intros a Big;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Q47.
