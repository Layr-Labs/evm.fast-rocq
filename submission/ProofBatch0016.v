From Candidate Require Import ProofBatch0006 ProofBatch0002 ProofBatch0005 ProofBatch0004 ProofBatch0000 ProofBatch0003 ProofBatch0014 ProofBatch0015 ProofBatch0011 ProofBatch0008 ProofBatch0009 ProofBatch0010 ProofBatch0012 ProofBatch0001 ProofBatch0007.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit Require words bitstring alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm asmProps asmSem.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Parameters SourceSemantics NatE SubmissionModel Challenge Observations BaselineArtifactLayout BaselineCompiler.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.compiler.backend.semantics Require targetSem targetProps wordSem backendProps labSem labProps.
From InitE.Target Require ReducedTypes Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderStep ReducedEncoderPaths ReducedEncoderCases.
From Stdlib Require Lia Setoid NArith.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.encoders.riscv.proofs Require riscv_targetProof.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.integer Require integer_word.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.cakeml.misc Require misc.
From Galette.HOL.examples.l3_machine_code.riscv.model Require riscv.
From Galette.HOL.examples.l3_machine_code.riscv.step Require riscv_step.
From Galette.HOL.src.relation Require relation.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.backend Require lab_to_target labLang wordLang backend lab_filter.
From InitE.Baseline Require Submission BootstrapComposition BootstrapEvaluator BootstrapSteps Metadata SubmissionFacts BootstrapMemory BootstrapProgram BootstrapPrefix BootstrapCopyLoop BootstrapCopyInvariant BootstrapCopyChecked BootstrapCodeFacts BootstrapTail BootstrapInitialRelation BootstrapFfiTrace.
From Galette.cakeml.semantics.proofs Require evaluateProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
From InitE.Compilation Require CompilerConfig Sections.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module Qz200.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qzc8 Qzc7.
Open Scope N_scope.
Import Qz5d Qzb7 Qz80 Qz5 Qz3.
Import Ast.
Definition decoder_names:=transaction_dependencies ++ map strlit ["decode_access_list";"decode_authorizations";"decode_transaction_rlp";"decode_transaction"].
Definition decoder_table:=fold_left add_with_ticks decoder_names (affine_prices 1).

Import panLang.
Import panSem.
Import Qz7f Qzc Qz10 Qz81 Qz18 Qz1c7 Qz1c2.


Lemma decoder_table_sound {F}:@normal_env F (normal_lookup decoder_table).
Proof.
unfold decoder_table;generalize (@affine_prices_sound F 1);generalize (affine_prices 1).
induction decoder_names as [|f fs IH];intros m Env;cbn [fold_left];[exact Env|apply IH,add_with_ticks_sound,Env].
Qed.
End Qz200.

Module Qz201.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1ff Qz200 Qz80 Qzb Qzc7 Qzcf Qz5 Qz3 Qzc Qz7f.
Open Scope N_scope.
Definition reprice_decoder (m:summary_map) f:summary_map:=
match FLOOKUP guest_table f with Some(_,(body,_))=>
match descriptor_quote (normal_lookup m) body with Some price=>m |+ (f,price)|None=>m end
|None=>m end.
Definition bounded_decoders:=map strlit ["decode_access_list";"decode_authorizations";"decode_blob_hashes";"decode_transaction_rlp";"decode_transaction"].
Definition bounded_table:=fold_left reprice_decoder bounded_decoders decoder_table.

Lemma reprice_decoder_sound {F} m f: @normal_env F (normal_lookup m) -> List.In f bounded_decoders ->
@normal_env F (normal_lookup (reprice_decoder m f)).
Proof.
intros Env InF;unfold reprice_decoder.
destruct(FLOOKUP guest_table f) as [[ps [body sh]]|] eqn:D;[|exact Env].
destruct(descriptor_quote (normal_lookup m) body) as [n|] eqn:Q;[|exact Env].
apply (put_body_bound m f ps body sh n Env D).
unfold bounded_decoders in InF;cbn [map List.In] in InF.
destruct InF as [<- | [<- | [<- | [<- | [<- | []]]]]].
all:lazymatch type of D with FLOOKUP guest_table (strlit ?key)=_ =>
let decl:=lazymatch key with
| "decode_access_list"=>constr:(guestFn_decode_access_list)
| "decode_authorizations"=>constr:(guestFn_decode_authorizations)
| "decode_blob_hashes"=>constr:(guestFn_decode_blob_hashes)
| "decode_transaction_rlp"=>constr:(guestFn_decode_transaction_rlp)
| "decode_transaction"=>constr:(guestFn_decode_transaction) end in
assert (Body:body=function_body decl) by
(let project:=constr:(fun row:option (list(mlstring*shape)*(prog 64*shape))=>match row with Some(_, (p,_))=>p|None=>Skip end) in
change (project (Some(ps,(body,sh)))=function_body decl);rewrite <-D;vm_compute;reflexivity);
subst body end.
1-3:eapply access_descriptor_budget;[exact Env|auto|exact Q].
all:refine (normal_quote_using_sound _ _ Env _ _ _ Q);
unfold function_body;cbn [guestFn_decode_transaction_rlp guestFn_decode_transaction panLang.body loop_obligations];
repeat split.
Qed.

Lemma fold_selected {A B:Type} (step:A->B->A) (P:A->Prop) (selected:list B) :
(forall a b,P a -> List.In b selected -> P(step a b)) ->
forall xs a,(forall b,List.In b xs -> List.In b selected) -> P a -> P(fold_left step xs a).
Proof.
intros S xs;induction xs as [|x xs IH];intros a Sub H;[exact H|].
cbn [fold_left];apply IH;[intros b Member;apply Sub;right;exact Member|apply S;[exact H|apply Sub;left;reflexivity]].
Qed.


Definition bounded_decode_price:=3416181482492218807043679984839084058151677260038763581040568869306845348784890.


Local Opaque bounded_table normal_lookup bounded_decode_price.


Local Transparent bounded_decode_price.
End Qz201.

Module Qz202.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qz7 Qz1 Qz3 Qze Qz80 Qz167 Qz107 Qzcb Qzc Qz18 Qz5 Qzb.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz1f7 Qz1ef Qzb5 Qzc7 Qz12f.
Import panProps.
Import Qz1f8 Qz4d Qz67 Qz8f Qz147 Qzcd Qzd.
Local Opaque evaluate guest_table.
Import Qz1f6 Qzf Qz7f Qz1f5 Qz10 Qz2 Qzc Qz11.
Import Qz1fa Qz1fb Qzc8 Qz80.
Definition host_helpers:=map strlit ["trap_with";"alloc";"ssz_fail";"ssz_split_var_list";
"decode_bytes_list";"ssz_check_offsets";"ssz_fixed_list_count";"decode_payload";"decode_requests";"decode_stateless_input"].
Definition host_decoders:=fold_left add_with_ticks host_helpers FEMPTY.
Import Qz1fc Qz201.
Definition host_decoders_sound {F}:@normal_env F (normal_lookup host_decoders):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) host_helpers
(fun a b H _=>add_with_ticks_sound a b H) host_helpers FEMPTY (fun b H=>H) normal_seed_sound.
Definition decoder_call:=match host_binding with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition decoder_call_price:=14554481074156836243531.
Example decoder_call_quote:normal_quote (normal_lookup host_decoders) decoder_call=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((statement_steps pre_call+1823)+(statement_steps host_binding+(mapped_blob_price+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):
mapped s -> sh_memaddrs s=sharedDomain ->
Qzcb.work_at s (function_body guestFn_decode_host_input) mapped_host_price.
Proof.
intros M Dom;change (function_body guestFn_decode_host_input) with (Seq pre_call host_binding).
apply seq_after_work.
- apply discard_call_work;intros vs p ls sh [= <-] L;unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;
destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
intros r t k;exact(ssz_header_work (set_locals ls(dec_clock s)) r t k M).
- intros mid A;pose proof(mapped_preserved _ _ _ _ A M) as Mm;destruct(evaluate_invariants _ _ _ _ A) as (_ & Sh & _).
unfold host_binding;apply declaration_call_work_at with (post:=fun _=>True);[exact Mm| |].
+ intros ps p ret ls D;rewrite input_blob_decl in D;injection D as <- <- <-;split;[|auto].
exact(mapped_input_blob_work (set_locals ls(dec_clock mid)) Mm (eq_trans Sh Dom)).
+ intros u ls Mu _ r t k;exact(normal_quote_sound _ host_decoders_sound _ _ decoder_call_quote (set_locals ls u) r t k Mu).
Qed.
End Qz202.

Module Qz203.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Lemma returned_binding_work_at {F} key sh f args tail a b (s:state 64 F) (post:panSem.v 64 ->state 64 F -> Prop) :
mapped s ->
(forall params body ret ls, FLOOKUP guest_table f=Some(params,(body,ret)) ->
let entry:=set_locals ls (dec_clock s) in Qzcb.work_at entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post v u) ->
(forall (u:state 64 F) v, mapped u -> post v u -> Qzcb.work_at (set_var key v (set_locals (locals s) u)) tail b) ->
Qzcb.work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table f) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => destruct (call ps body ret ls eq_refl) as [paid returns] end;
pose proof (paid res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (cont u _ mid (returns _ _ R) o final z T good H) end.
injection W as <-;lia.
Qed.
Definition result_prices:=add_normal (add_normal FEMPTY (strlit "st_le32")) (strlit "st_le64").
Lemma result_env {F}:@normal_env F (normal_lookup result_prices).
Proof. repeat apply add_normal_sound;exact normal_seed_sound. Qed.
Definition serializer_quote:=scan_site_quote (normal_lookup result_prices) serializer.
Definition writer_quote:=loop_prices statement_steps (function_body guestFn_output_write).
Example output_prices_checked:(serializer_quote,writer_quote)=(Some 531,Some(9,17)).
Proof. vm_compute;reflexivity. Qed.
Lemma output_site_fine {F} (s:state 64 F) src len w:
mapped s -> eval s len=Some(ValWord w) -> let site:=discard "output_write" [src;len] in
Qzcb.work_at s site (statement_steps site+(9+17*w2n w)).
Proof.
intros M Len site;apply discard_call_work;intros vs b ls sh Args L.
cbn [OPT_MMAP] in Args;rewrite Len in Args;destruct(eval s src) as [v|];[|discriminate Args];injection Args as <-.
unfold lookup_code in L;rewrite (proj1 M),(proj1 output_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros r t k E Nt W.
lazymatch type of W with source_work _ _ ?st=Some k=>set(entry:=st) in * end.
pose proof(output_write_cost entry w eq_refl) as Clock.
pose proof(reflected_loop_work statement_steps _ _ _ entry k (f_equal snd output_prices_checked) W) as Bound.
change(clock entry<=w2n w+clock(snd(evaluate(function_body guestFn_output_write,entry)))) in Clock.
nia.
Qed.
Definition write_result:=discard "output_write" [local_arg "out";increment(strlit "n")(n2w 1)].
Definition serialized_fine_price args st halt a b:=
statement_steps(DecCall(strlit "n") One (strlit "serialize_result") args (output_sequence st halt))+
(531+(1+(a+(1+((statement_steps write_result+(9+17*44))+b))))).
Lemma serialized_fine_work {F} args st halt a b:
normal_quote no_prices st=Some a ->counter_effect(strlit "n") st=Some 0 ->normal_quote no_prices halt=Some b ->
@fine_budget F statement_steps (DecCall(strlit "n") One (strlit "serialize_result") args (output_sequence st halt))
(serialized_fine_price args st halt a b).
Proof.
intros S Keeps H s r t k M;apply returned_binding_work_at with (post:=fun v _=>v=ValWord(n2w 43));[exact M| |].
- intros ps p sh ls D;rewrite (proj2 output_code_lookup) in D;injection D as <- <- <-;split.
+ intros o u j;exact(scan_site_quote_sound _ result_env _ _ (f_equal fst output_prices_checked) (set_locals ls(dec_clock s)) o u j M).
+ intros v u;exact(returns_literal_sound _ _ serializer_result _ u v).
- intros u v Mu ->;unfold output_sequence;apply seq_after_work.
+ intros o last j;exact(normal_quote_sound _ empty_prices_sound _ _ S (set_var (strlit "n")(ValWord(n2w 43))(set_locals(locals s)u)) o last j Mu).
+ intros z R;pose proof(mapped_preserved _ _ _ _ R Mu) as Mz.
lazymatch type of R with evaluate(_,?start)=_=>assert(N:has_word start(strlit "n")(n2w 43)) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(counter_effect_sound _ _ _ Keeps start _ N) as Preserve end.
rewrite R,(proj1 WORD_ADD_0) in Preserve.
apply sequence_work_at;[exact Mz| |exact(@normal_quote_sound F _ empty_prices_sound _ _ H)].
exact(output_site_fine z _ _ (n2w 44) Mz (increment_eval _ _ _ (n2w 1) Preserve)).
Qed.
Definition failed_output_price:=serialized_fine_price
[local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]
(fst(fst error_path)) (snd error_path) (statement_steps(fst(fst error_path))) 8.
Lemma failed_output_work {F}:@fine_budget F statement_steps decode_handler failed_output_price.
Proof. exact(@serialized_fine_work F [local_arg "out";local_arg "z32";panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)] (fst(fst error_path)) (snd error_path) 5 8 eq_refl eq_refl eq_refl). Qed.
Definition successful_output_price:=serialized_fine_price (fst(fst success_parts)) (snd(fst success_parts)) (snd success_parts) (statement_steps(snd(fst success_parts))) 8.
Lemma successful_output_work {F}:@fine_budget F statement_steps success_output successful_output_price.
Proof. exact(@serialized_fine_work F (fst(fst success_parts)) (snd(fst success_parts)) (snd success_parts) 5 8 eq_refl eq_refl eq_refl). Qed.
End Qz203.

Module Qz204.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qzc8 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Definition startup_helpers:=map strlit ["mem_init";"trap_with";"alloc";"sha256_init";"keccak_init";"ssz_init";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";"heap_mark";"heap_release";"evm_init";"st_be32";"bswap64";"st_be64";"addr_from_words";"fork_init"].
Definition entry_prices:=fold_left add_with_ticks startup_helpers FEMPTY.
Definition entry_prices_sound {F}:@normal_env F (normal_lookup entry_prices):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) startup_helpers
(fun a b H _=>add_with_ticks_sound a b H) startup_helpers FEMPTY (fun b H=>H) normal_seed_sound.
Definition shared_work_budget {F} p n:=forall s:state 64 F,mapped s ->sh_memaddrs s=sharedDomain ->Qzcb.work_at s p n.
Fixpoint fine_prefix (fuel:nat) prices (p:prog 64):option N*prog 64:=
match fuel,p with S d,Seq a b=>let '(n,tail):=fine_prefix d prices b in
(prefix_grade 1 (sum_grades (normal_quote prices a) n),tail)
|_,_ =>(Some 0,p) end.


Definition startup_quote:=fine_prefix 14 (normal_lookup entry_prices) (function_body guestFn_main).
Definition startup_fine_price:=3262348592921021522241898629782.
Example checked_startup_prefix:startup_quote=(Some startup_fine_price,main_work).
Proof. vm_compute;reflexivity. Qed.
Definition caught_decode_price:=statement_steps input_call+(mapped_host_price+failed_output_price).
Lemma caught_decoder_work {F}:@shared_work_budget F input_call caught_decode_price.
Proof.
intros s M D;apply handled_call_work;[exact M| |exact failed_output_work].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP guest_table(strlit "decode_host_input")=Some([], (function_body guestFn_decode_host_input,One))) by (vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _ <- _;exact(mapped_host_decoder_work (set_locals ls(dec_clock s)) M D).
Qed.
End Qz204.

Module Qz205.
Import Base.
Import words.
Import list.
Import extra.
Import option.
Import finite_map alist.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qzc Qz0 Qzf Qz10.
Open Scope N_scope.

Import mlstring.
(** An empty argument list contributes no operand work. Reserve one unit at
    a nullary entry when its callee starts with a different kind of statement. *)
Definition nullary_head (p:prog 64) :=
match p with Call _ f [] | DecCall _ _ f [] _ => Some f | _ => None end.
Definition head_bonus f : N :=
match FLOOKUP guest_table f with
| Some (_, (p,_)) => match nullary_head p with None=>1 | Some _=>0 end
| None=>0 end.
Definition entry_credit (p:prog 64) :=
match nullary_head p with None=>2 | Some f=>head_bonus f end.
Fixpoint paired_body (p:prog 64) : bool :=
match p with
| Tick => false
| Seq a b | If _ a b => paired_body a && paired_body b
| Dec _ _ _ b | While _ b | DecCall _ _ _ _ b
| Call (Some (_,Some (_,(_,b)))) _ _ => paired_body b
| _ => true end.










Local Opaque guest_table.














Local Opaque head_bonus entry_credit statement_steps evaluate.
(** Three units per fine source step pay four per clock tick. The entry
    credit is kept on the left so a caller can use its callee's surplus. *)
Section Simulation.
Context {F:Type}.






End Simulation.
End Qz205.

Module Qz206.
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
Import Qz205 Qz5 Qzc Qz0 Qzf Qz10.
Open Scope N_scope.

Fixpoint segment_base (p:prog 64):N:=statement_steps p+match p with
|Seq x y=>segment_base x+segment_base y|If _ x y=>N.max(segment_base x)(segment_base y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call (Some(_,Some(_,(_,q)))) _ _=>segment_base q
|_=>0 end.
Fixpoint loop_maximum (p:prog 64):N:=match p with
|Seq x y|If _ x y=>N.max(loop_maximum x)(loop_maximum y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q)))) _ _=>loop_maximum q
|While _ q=>N.max (statement_steps p+segment_base q) (loop_maximum q)
|_=>0 end.




Local Abbreviation rate:=13580.
Fixpoint segments_ok (p:prog 64):bool:=match p with
|Seq x y|If _ x y=>segments_ok x && segments_ok y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q)))) _ _=>segments_ok q
|While _ q=>(statement_steps p+segment_base q<=?rate)&&segments_ok q
|_=>true end.
Definition function_ok (fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(_,(_, (p,_))):=fn in segments_ok p && (segment_base p<=?rate).
Example guest_segments_checked:List.forallb function_ok (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma segment_lookup fs f args p sh:List.forallb function_ok fs=true ->
FLOOKUP (FUPDATE_LIST FEMPTY fs) f=Some(args,(p,sh)) ->segments_ok p=true /\ segment_base p<=rate.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:A;[|discriminate].
intros [= ->];apply ALOOKUP_In in A;apply List.in_rev in A;rewrite List.forallb_forall in H.
specialize(H _ A);apply Bool.andb_true_iff in H as [Ok B];split;[exact Ok|apply N.leb_le,B].
Qed.
Lemma guest_segment_lookup f args p sh:FLOOKUP guest_table f=Some(args,(p,sh)) ->segments_ok p=true /\ segment_base p<=rate.
Proof. exact(segment_lookup (functions guestAst) f args p sh guest_segments_checked). Qed.
Local Opaque guest_table guestAst.
Lemma segment_callee {F} (s:state 64 F) f (vs:list(panSem.v 64)) p ls rt:code s=guest_table ->lookup_code(code s) f vs=Some(p,(ls,rt)) ->
segments_ok p=true /\ segment_base p<=rate.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP guest_table f) as [[args [q sh]]|] eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros [= <- _ <-].
exact(guest_segment_lookup f args q sh L).
Qed.
Local Opaque evaluate guest_table statement_steps.
Section Work.
Context {F:Type}.
Definition segment_run (f:@subrun F) p:=forall (st:state 64 F) k,segments_ok p=true ->code st=guest_table -> f p st=Some k ->
k+rate*clock(snd(evaluate(p,st)))<=segment_base p+rate*clock st.
Lemma segment_layer lower:(forall p,segment_run lower p)->forall p,segment_run(work_layer statement_steps lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try solve [cbn [work_layer] in W;injection W as <-;lazymatch goal with |-context[evaluate(?q,?state0)]=>
destruct(evaluate(q,state0)) as [outcome_ final_] eqn:E;pose proof(evaluate_clock _ _ _ _ E) end;cbn [segment_base snd];lia].
all:lazymatch type of W with work_layer _ _ ?q _ = _=>assert(Own:statement_steps q<=segment_base q) by (cbn [segment_base];lia) end.
all:pose proof V as Whole;cbn [segments_ok] in V;try apply Bool.andb_true_iff in V as [V1 V2].
all:try match type of V1 with (_<=?_)=true=>apply N.leb_le in V1 end.
all:rewrite evaluate_eqn;cbn [evaluate_body];rewrite ?fix_clock_evaluate;cbn [work_layer] in W.

- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try (try injection W as <-; cbn [snd]; cbn [segment_base]; lia).
destruct (work_layer statement_steps lower p _) as [n|] eqn:A; [|discriminate W].
pose proof (IHp (set_locals (locals st |+ (m,v)) st) _ V M A) as C. destruct (evaluate (p,_)); injection W as <-.
cbn [snd clock set_locals] in *; cbn [segment_base]; lia.
- destruct (work_layer statement_steps lower p1 st) as [n|] eqn:A;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E; try discriminate W;
pose proof (IHp1 _ _ V1 M A) as C; rewrite E in C; cbn [snd] in *.
+ injection W as <-; cbn [segment_base]; lia.
+ destruct (work_layer statement_steps lower p2 t) as [more|] eqn:B; [|discriminate].
pose proof (IHp2 _ _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cbn [segment_base]; lia.
- destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cbn [snd]; cbn [segment_base]; lia).
destruct (negb _); match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer statement_steps lower q t) eqn:A; [|discriminate W];
match goal with IH : segment_run _ q |- _ => pose proof (IH _ _ ltac:(assumption) M A) end end;
injection W as <-; cbn [segment_base]; lia.
- unfold enters_loop in W. destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cbn [snd]; cbn [segment_base]; lia).
destruct (negb (bool_decide _)); [|try injection W as <-; cbn [snd]; cbn [segment_base]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd clock empty_locals set_locals];cbn [segment_base]; lia|apply N.eqb_neq in Z].
cbn [negb andb] in W. rewrite ?fix_clock_evaluate.
destruct (work_layer statement_steps lower p (dec_clock st)) as [n|] eqn:A;
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E; try discriminate W.
pose proof (IHp (dec_clock st) _ V2 M A) as C. rewrite E in C. change (n+rate*clock t<=segment_base p+rate*(clock st-1)) in C.
destruct r as [[]|]; cbn [repeats_loop] in W;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; cbn [segment_base]; lia].
all: destruct (lower (While e p) t) as [more|] eqn:B; [|discriminate W];
pose proof (low (While e p) t _ Whole (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as Tail;cbn [segment_base] in Tail; injection W as <-; cbn [segment_base]; lia.
- unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd clock empty_locals set_locals];cbn [segment_base]; lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (segment_callee _ _ _ _ _ _ M L) as [valid credit].
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. change (n+rate*clock t<=segment_base body+rate*(clock st-1)) in C.
destruct r as [[]|]; destruct o as [[dest [[tag [var h]]|]]|]; cbn beta iota in W,V;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; cbn [segment_base]; lia].
all: repeat match goal with
| |- context [if ?test then _ else _] => destruct test
| dest : option (varkind * _) |- _ => destruct dest as [[? ?]|]
| |- context [FLOOKUP ?m ?v] => destruct (FLOOKUP m v)
end; try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
try solve [injection W as <-; cbn [snd clock set_kvar set_var set_global upd_locals set_locals set_globals empty_locals]; cbn [segment_base]; lia].
all: match goal with |- context [evaluate (?h,?u)] =>
destruct (lower h u) as [more|] eqn:B; [|discriminate W];
pose proof (low h u _ V (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D end;
injection W as <-; cbn [clock set_var upd_locals set_locals] in D; cbn [segment_base]; lia.
- unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cbn [snd];cbn [segment_base]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd clock empty_locals set_locals];cbn [segment_base]; lia|apply N.eqb_neq in Z].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (segment_callee _ _ _ _ _ _ M L) as [valid credit].
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. change (n+rate*clock t<=segment_base body+rate*(clock st-1)) in C.
destruct r as [[]|]; cbn beta iota in W;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; cbn [segment_base]; lia].
destruct (andb _ _); [|injection W as <-; cbn [snd]; cbn [segment_base]; lia].
match type of W with context [lower ?q ?u] =>
destruct (lower q u) as [more|] eqn:B; [|discriminate W];
pose proof (low q u _ V (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D; destruct (evaluate (q,u)) end.
injection W as <-; cbn [snd clock set_var upd_locals set_locals] in *; cbn [segment_base]; lia.
Qed.
Theorem source_segment_bound p (s:state 64 F) k:
segments_ok p=true ->code s=guest_table ->source_work statement_steps p s=Some k ->
k+rate*clock(snd(evaluate(p,s)))<=segment_base p+rate*clock s.
Proof.
assert(H:forall d p,segment_run(work_at statement_steps d)p).
{ induction d;apply segment_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Work.
End Qz206.

Module Qz207.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.
Definition segment_price p ticks:=segment_base p+13580*ticks.
Lemma tick_work {F} p n:segments_ok p=true ->@terminating_budget F p n ->@fine_budget F statement_steps p (segment_price p n).
Proof.
intros Checked Budget s r t k M E Nt W;pose proof(source_segment_bound p s k Checked (proj1 M) W) as Bound;
rewrite E in Bound;cbn [snd] in Bound;specialize(Budget s r t M E Nt);unfold segment_price;lia.
Qed.
Lemma tick_callee_work {F} f args p ret ticks:
FLOOKUP guest_table f=Some(args,(p,ret)) ->ALL_DISTINCT(List.map fst args)=true ->
@terminating_callee F f ticks ->@fine_budget F statement_steps p (segment_price p ticks).
Proof.
intros Decl Distinct Paid;set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table f vs=Some(p,(FEMPTY |++ ZIP(List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite Decl,Distinct;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
apply tick_work;[exact(proj1(guest_segment_lookup f args p ret Decl))|exact(Paid vs _ _ _ L)].
Qed.
Definition merkle_segment_price:=segment_price (function_body guestFn_htr_new_payload_request) hash_ticks.
Lemma merkle_segments_work {F}:@fine_budget F statement_steps (function_body guestFn_htr_new_payload_request) merkle_segment_price.
Proof.
eapply(tick_callee_work (strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)] _ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply terminating_of_mapped;exact(@full_hash_cost F _ _ _ _ L).
Qed.
Example merkle_segments_checked:merkle_segment_price=22458922263242634874926431550420877153016634004280799.
Proof. vm_compute;reflexivity. Qed.
End Qz207.

Module Qz208.
(** Direct target budgeting for an already certified ROM. The existing
    certificate supplies the matching outcome. The additional proof only
    has to exclude timeout at the proposed target budget. *)
Import Base.
Import list_to_set.
Import pred_set.
Import ffi.
Import asmProps.
Import targetSem targetProps.
Import ReducedTypes Configuration.
Import GasLimit.
Import NatE SubmissionModel Challenge SourceSemantics Observations.
Open Scope N_scope.

Definition timed_out {F} sub (io : ffi_state F) k ms :=
fst (evaluate (machineConfig sub) io k ms) = TimeOut.

Definition with_budget (sub : Submission) (k : N) :=
Build_Submission (code sub) (finite k) (anchorPc sub) (names sub) (first sub) (extra sub).

Theorem finite_of_target_budget sub k :
Certificate sub infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
~ timed_out sub (sourceFfi input) k (initialState sub input)) ->
Certificate (with_budget sub k) (finite k).
Proof.
intros [_ A H] bounded. constructor.
- reflexivity.
- destruct A; constructor; assumption.
- intros input gas out events src cov.
destruct (H input gas out events src cov)
as [n [_ [r [post [io [run obs]]]]]].
exists k. split; [apply N.le_refl|]. exists r,post,io. split; [|exact obs].
change (evaluate (machineConfig sub) (sourceFfi input) k (initialState sub input) = (Halt r,(post,io))).
destruct (N.le_ge_cases n k) as [L|L].
+ eapply evaluate_clock_le; [exact run|discriminate|exact L].
+ specialize (bounded input gas out events src cov). unfold timed_out in bounded.
destruct (evaluate (machineConfig sub) (sourceFfi input) k (initialState sub input))
as [r0 [s0 io0]] eqn:E; cbn [fst] in bounded.
pose proof (evaluate_clock_le _ _ _ _ _ _ _ _ E bounded L) as same.
congruence.
Qed.

Definition ordinary_pc sub ms :=
(get_pc riscvTarget ms) IN
(prog_addresses (machineConfig sub) DIFF set (ffi_entry_pcs (machineConfig sub))).

(** Every surviving ordinary instruction uses one target tick. If any
    evaluator validity check fails, the result is Error, eliminating that
    path from a proof by contradiction starting with TimeOut. *)
Lemma ordinary_timeout_step {F} sub (io : ffi_state F) k ms :
ordinary_pc sub ms ->
timed_out sub io (N.succ k) ms -> timed_out sub io k (riscvNext ms).
Proof.
intros pc_ok. unfold timed_out. rewrite (evaluate_eqn _ _ (N.succ k)).
assert (Z : (N.succ k =? 0) = false) by (apply N.eqb_neq; lia). rewrite Z.
replace (N.succ k - 1) with k by lia. unfold evaluate_body.
destruct (classical_dec _) as [P|P]; [|contradiction].
destruct (classical_dec _); [|discriminate].
cbn [apply_oracle]. destruct (classical_dec _); [|discriminate].
exact (fun x => x).
Qed.

Lemma timeout_downward {F} sub (io : ffi_state F) k n ms :
k <= n -> timed_out sub io n ms -> timed_out sub io k ms.
Proof.
unfold timed_out. intros L T.
destruct (evaluate (machineConfig sub) io k ms) as [r [s f]] eqn:E; cbn [fst].
destruct r; try reflexivity;
rewrite (evaluate_clock_le _ _ _ _ _ _ _ _ E ltac:(discriminate) L) in T;
discriminate.
Qed.

(** The final state is computed by the actual reduced target step. The
    length counts dynamic dispatches, including taken branches. *)
Fixpoint ordinary_steps sub (count : nat) ms : Prop * riscv_state :=
match count with
| O => (True,ms)
| S n => let (valid,last) := ordinary_steps sub n (riscvNext ms) in
(ordinary_pc sub ms /\ valid,last)
end.

Lemma ordinary_steps_timeout {F} sub (io : ffi_state F) n ms k :
fst (ordinary_steps sub n ms) ->
timed_out sub io (N.of_nat n + k) ms ->
timed_out sub io k (snd (ordinary_steps sub n ms)).
Proof.
revert ms. induction n as [|n IH]; intros ms; [exact (fun _ x => x)|].
cbn [ordinary_steps]. specialize (IH (riscvNext ms)).
destruct (ordinary_steps sub n (riscvNext ms)) as [P last].
intros [first rest] T. apply IH; [exact rest|].
apply ordinary_timeout_step; [exact first|].
rewrite Nat2N.inj_succ, N.add_succ_l in T. exact T.
Qed.

Import panLang.
Import panSem.

(** A source phrase carries a budget in target evaluator steps. Entry and
    exit relations identify its compiled program points and live values.
    The target FFI state is threaded separately from the source FFI. *)
Section WeightedSource.
Context {F G : Type} (sub : Submission).
Local Abbreviation boundary := (state 64 F -> ffi_state G -> riscv_state -> Prop).

Definition compiled_budget (p : prog 64) (entry : boundary)
(exit : option (panSem.result 64) -> boundary) (weight : N) : Prop :=
forall s io ms, entry s io ms ->
let (r,t) := panSem.evaluate (p,s) in
r <> Some panSem.TimeOut -> forall k, timed_out sub io (weight+k) ms ->
exists io2 ms2, exit r t io2 ms2 /\ timed_out sub io2 k ms2.

(** Connect a native straight-line path to a source phrase by proving its
    entry/exit relation. Its weight is the path length in target steps. *)
Lemma compiled_ordinary_path p (entry : boundary) (exit : option (panSem.result 64) -> boundary) count :
(forall s io ms, entry s io ms ->
let (r,t) := panSem.evaluate (p,s) in
r <> Some panSem.TimeOut -> fst (ordinary_steps sub count ms) /\
exit r t io (snd (ordinary_steps sub count ms))) ->
compiled_budget p entry exit (N.of_nat count).
Proof.
intros H s io ms E. specialize (H s io ms E).
destruct (panSem.evaluate (p,s)) as [r t]. intro complete. destruct (H complete) as [path post].
intros k T. eexists; eexists; split; [exact post|].
exact (ordinary_steps_timeout sub io count ms k path T).
Qed.

(** The sum is conservative for early exits. Both component weights are
    already in RISC-V steps, independent of the source evaluation clock. *)
Theorem compiled_seq p q entry middle exit x y :
compiled_budget p entry (fun r => match r with
| None => middle | Some _ => exit r end) x ->
compiled_budget q middle exit y ->
compiled_budget (Seq p q) entry exit (x+y).
Proof.
intros P Q s io ms E. rewrite evaluate_eqn; cbn [evaluate_body].
rewrite fix_clock_evaluate. specialize (P s io ms E).
destruct (panSem.evaluate (p,s)) as [[r|] t].
- intros complete k T. rewrite <- N.add_assoc in T.
destruct (P complete _ T) as [io2 [ms2 [R T2]]].
exists io2,ms2. split; [exact R|eapply timeout_downward; [|exact T2]; lia].
- destruct (panSem.evaluate (q,t)) as [r u] eqn:Run. intros complete k T.
rewrite <- N.add_assoc in T. destruct (P ltac:(discriminate) _ T) as [io2 [ms2 [M T2]]].
specialize (Q t io2 ms2 M). rewrite Run in Q. exact (Q complete k T2).
Qed.
(** The test can have its own native dispatch cost. Its simulation
    establishes the entry relation of the branch chosen by Pancake. *)
Theorem compiled_if guard p q (entry yes no : boundary) exit dispatch x y :
(forall s io ms, entry s io ms ->
exists w, panSem.eval s guard = Some (Val (Word w)) /\
forall k, timed_out sub io (dispatch+k) ms ->
exists io2 ms2,
(if negb (bool_decide (w = words.n2w 0)) then yes else no) s io2 ms2 /\
timed_out sub io2 k ms2) ->
compiled_budget p yes exit x -> compiled_budget q no exit y ->
compiled_budget (If guard p q) entry exit (dispatch + N.max x y).
Proof.
intros route P Q s io ms E. destruct (route s io ms E) as [w [guard_value jump]].
rewrite panSem.evaluate_eqn; cbn [panSem.evaluate_body]; rewrite guard_value.
destruct (negb (bool_decide (w = words.n2w 0)));
[destruct (panSem.evaluate (p,s)) as [r t] eqn:R |
destruct (panSem.evaluate (q,s)) as [r t] eqn:R];
intros complete k T; rewrite <- N.add_assoc in T;
destruct (jump _ T) as [io2 [ms2 [at_branch T2]]].
- specialize (P s io2 ms2 at_branch). rewrite R in P.
apply (P complete k). eapply timeout_downward; [|exact T2]; lia.
- specialize (Q s io2 ms2 at_branch). rewrite R in Q.
apply (Q complete k). eapply timeout_downward; [|exact T2]; lia.
Qed.
End WeightedSource.

(** A loop summary in target-step units. At each visit to the header the
    proof may charge a bounded block and either reach the source exit or
    exhibit a smaller rank. Rank can measure bytes remaining, rounds, or
    another source quantity related to machine registers at the header. *)
Section RankedBlock.
Context {G : Type} (sub : Submission).
Variable header : nat -> ffi_state G -> riscv_state -> Prop.
Variable done_at : ffi_state G -> riscv_state -> Prop.
Variable weight : N.



End RankedBlock.

Section SourcePrices.
Context {F G : Type} (sub : Submission).
Local Abbreviation boundary := (state 64 F -> ffi_state G -> riscv_state -> Prop).

(** A price is attached to a particular source occurrence through its
    entry/exit relations. The same operation can therefore have different
    prices at different program points after allocation or optimization. *)
Record phrase_price (p : prog 64) (entry : boundary)
(exit : option (panSem.result 64) -> boundary) : Type := {
target_ticks : N;
price_sound : compiled_budget sub p entry exit target_ticks
}.
Arguments target_ticks {p entry exit} _.
Arguments price_sound {p entry exit} _.

Definition sequence_price p q entry middle exit
(first : phrase_price p entry (fun r => match r with
| None => middle | Some _ => exit r end))
(second : phrase_price q middle exit) : phrase_price (Seq p q) entry exit :=
{| target_ticks := target_ticks first + target_ticks second;
price_sound := compiled_seq sub p q entry middle exit _ _
(price_sound first) (price_sound second) |}.

Definition branch_price guard p q (entry yes no : boundary) exit dispatch
(route : forall s io ms, entry s io ms ->
exists w, panSem.eval s guard = Some (Val (Word w)) /\
forall k, timed_out sub io (dispatch+k) ms ->
exists io2 ms2,
(if negb (bool_decide (w = words.n2w 0)) then yes else no) s io2 ms2 /\
timed_out sub io2 k ms2)
(left : phrase_price p yes exit) (right : phrase_price q no exit) :
phrase_price (If guard p q) entry exit :=
{| target_ticks := dispatch + N.max (target_ticks left) (target_ticks right);
price_sound := compiled_if sub guard p q entry yes no exit dispatch _ _
route (price_sound left) (price_sound right) |}.
Definition straight_line_price p (entry : boundary) (exit : option (panSem.result 64) -> boundary) count
(path : forall s io ms, entry s io ms ->
let (r,t) := panSem.evaluate (p,s) in
r <> Some panSem.TimeOut -> fst (ordinary_steps sub count ms) /\
exit r t io (snd (ordinary_steps sub count ms))) :
phrase_price p entry exit :=
{| target_ticks := N.of_nat count;
price_sound := compiled_ordinary_path sub p entry exit count path |}.

(** Removing a source Skip that has identical entry and exit locations
    yields a zero-cost leaf in the calculator. *)
Definition skip_price (entry : boundary) :
phrase_price panLang.Skip entry (fun _ => entry).
Proof.
refine (straight_line_price panLang.Skip entry _ O _).
intros s io ms E. rewrite panSem.evaluate_eqn.
cbn [panSem.evaluate_body ordinary_steps fst snd]. auto.
Defined.
End SourcePrices.
End Qz208.

Module Qz209.
(** Generic encoded-path simulation over the original reduced carrier.
    Interference is arbitrary subject to the original reduced projection;
    every executed step obtains its support from the existing path witness. *)
Import Base.
Import Lia.
Import arithmetic.
Import words.
Import list.
Import pred_set.
Import asm asmSem asmProps.

Import riscv_targetProof.
Import ReducedTypes Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderStep.
Open Scope N_scope.

Import ReducedEncoderPaths.

Definition priced_encoding (s1 : asm_state 64) (i : asm.asm 64)
(s2 : asm_state 64) (s : ReducedTypes.riscv_state) : Prop :=
exists n, n+1 <= LENGTH (riscv_target.riscv_ast i) /\ forall env,
interference_ok env (proj Configuration.riscvTarget s1.(mem_domain)) ->
let pcs := all_pcs (LENGTH (encode (config Configuration.riscvTarget) i)) s1.(pc) in
asserts n (fun k s => env (n-k) (next Configuration.riscvTarget s)) s
(fun s' => state_ok Configuration.riscvTarget s' /\
(forall pc0, pc0 IN pcs 0 ->
get_byte Configuration.riscvTarget s' pc0 = get_byte Configuration.riscvTarget s pc0) /\
get_pc Configuration.riscvTarget s' IN pcs (code_alignment (config Configuration.riscvTarget)))
(fun s' => target_state_rel Configuration.riscvTarget s2 s') /\
asserts2 (n+1) (fun k => env (n+1-k)) (next Configuration.riscvTarget) s
(fun s1' s2' => forall x, x NOTIN s1.(mem_domain) ->
get_byte Configuration.riscvTarget s1' x = get_byte Configuration.riscvTarget s2' x).

Theorem priced_sim s1 i s2 s (instructions : list riscv.instruction) :
asm_step riscv_target.riscv_config s1 i s2 ->
target_state_rel Configuration.riscvTarget s1 s -> LENGTH instructions <= LENGTH (riscv_target.riscv_ast i) -> instructions <> [] ->
run_ok s1.(mem_domain) (A0_of s1 (embedriscv_state s)) instructions (PA_of s1 i) ->
QA_of s2 (arun (A0_of s1 (embedriscv_state s)) instructions) ->
priced_encoding s1 i s2 s.
Proof.
intros Hstep Hrel Hbound Hne Hrun HQA.
pose proof Hstep as (Hb & _ & _ & _ & Hasm & _ & _).
pose proof (proj1 (asm_relation_embedding s1 s) Hrel) as Hfullrel.
assert (Hr0 : rv_rel s1.(mem_domain) (embedriscv_state s) (A0_of s1 (embedriscv_state s))).
{ destruct Hfullrel as (Hok & Hpc & Hm & _).
split; [exact Hok|split; [reflexivity|split; [exact Hpc|]]].
intros a Ha; apply Hm; exact Ha. }
assert (Hdom : s2.(mem_domain) = s1.(mem_domain)) by (rewrite <- Hasm; apply asm_consts).
unfold priced_encoding; exists (LENGTH instructions-1); split.
{ destruct instructions; [congruence|cbn [LENGTH] in *; lia]. }
intros env Henv; cbv zeta.
unfold Configuration.riscvTarget in *; cbn [config next get_byte state_ok get_pc proj] in *.
split.
- refine (reduced_path_asserts s1.(mem_domain) env Henv _ _ (PA_of s1 i) (QA_of s2)
_ _ instructions s (A0_of s1 (embedriscv_state s)) _ Hne Hr0 Hrun HQA).
+ intros s' A' (Hok & Hg & Hpc & Hm) (HmA & HpcA); cbv beta.
change (forall a, a IN s1.(mem_domain) ->
ReducedTypes.riscv_state_MEM8 s' a = amem A' a) in Hm.
change (ReducedTypes.riscv_state_c_PC s' (ReducedTypes.riscv_state_procID s') = apc A') in Hpc.
split; [rewrite <- validity_embedding; exact Hok|split].
* intros pc0 Hpc0; assert (Hd : pc0 IN s1.(mem_domain)).
{ apply (bytes_in_memory_all_pcs _ _ 0 _ _ Hb); exact Hpc0. }
rewrite Hm by exact Hd; rewrite HmA.
destruct Hrel as (_ & _ & Hm0 & _); symmetry; apply Hm0; exact Hd.
* rewrite Hpc; exact HpcA.
+ intros s' A' (Hok & Hg & Hpc & Hm) (HpcA & HmA & HrA).
apply (proj2 (asm_relation_embedding s2 s')).
unfold target_state_rel.
cbn [riscv_target.riscv_target config next get_byte state_ok get_pc get_reg get_fp_reg proj
reg_count avoid_regs fp_reg_count riscv_target.riscv_config]; cbv beta.
split; [exact Hok|split; [rewrite Hpc; exact HpcA|split; [|split]]].
* intros ad Had; cbn.
change (forall a, a IN s1.(mem_domain) ->
ReducedTypes.riscv_state_MEM8 s' a = amem A' a) in Hm.
rewrite Hm by (rewrite <- Hdom; exact Had); apply HmA; exact Had.
* intros r (Hr & Hav); cbn in Hr,Hav |- *; unfold gregs in Hg.
change (ReducedTypes.riscv_state_c_gpr s' (ReducedTypes.riscv_state_procID s') = aregs A') in Hg.
rewrite Hg; apply HrA; assumption.
* intros r Hr; cbn in Hr; lia.
- replace (LENGTH instructions-1+1) with (LENGTH instructions)
by (destruct instructions; [congruence|cbn [LENGTH]; lia]).
refine (reduced_path_asserts2 s1.(mem_domain) env Henv instructions s
(A0_of s1 (embedriscv_state s)) _ Hr0 _).
apply run_ok_ok2 with (PA_of s1 i); exact Hrun.
Qed.
End Qz209.

Module Qz20a.
(** Assembly path proofs adapted from pinned Galette riscv_targetProof,
    commit6eab85e03c934eae714ecf5eb02061b55f2843c1, onto reduced enc_sim. *)
Import Base.
Import arithmetic.
Import bit.
Import words bitstring alignment.
Import fcp_defs.

Import integer_word.
Import list.
Import pred_set.
Import combin.
Import option.

Import misc.
Import asm asmSem asmProps.
Import riscv.
Import riscv_step.
Import riscv_target.
Open Scope N_scope.
Import riscv_targetProof.
Import Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderPaths.
Import ReducedEncoderCases.
Import Qz209.

(** Costed versions of the pinned reduced encoder cases. Each path supplies
    an upper bound on its dynamic length, including short conditional paths. *)
Lemma priced_alu s1 ii s2 ms l :
asm_step riscv_config s1 (Inst ii) s2 -> target_state_rel riscv_target s1 ms ->
riscv_ast (Inst ii) = l -> l <> [] -> forallb is_alu l = true ->
s2.(mem) = s1.(mem) ->
(forall r, r < 32 -> r <> 0 -> r <> 2 -> r <> 3 -> r <> 4 -> r <> 31 ->
aregs (arun (A0_of s1 ms) l) (n2w r) = s2.(regs) r) ->
priced_encoding s1 (Inst ii) s2 ms.
Proof.
intros Hs Hr Hl Hne Hall Hm Hregs. unfold A0_of in *.
destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & _ & Hasm & _).
pose proof Hs as (Hb & _).
destruct (alu_run s1 (Inst ii) s1.(mem_domain) l (A0_of s1 ms) Hal Hl Hne Hall Hb eq_refl eq_refl)
as (Hrun & Hpc & Hmem).
unfold A0_of in Hpc,Hmem,Hrun.
unfold A0_of in *.
apply (priced_sim s1 (Inst ii) s2 ms l Hs Hr ltac:(rewrite Hl; reflexivity) Hne Hrun).
split; [|split].
- rewrite Hpc, <- Hasm. reflexivity.
- intros a Ha. rewrite Hmem, Hm. reflexivity.
- intros r Hr0 Hav. apply avoid_iff in Hav as (H0 & H2 & H3 & H4 & H31). apply Hregs; assumption.
Qed.

Lemma priced_skip s1 s2 ms :
asm_step riscv_config s1 (Inst asm.Skip) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst asm.Skip) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
apply priced_alu with [ArithI (ADDI (n2w 0, n2w 0, n2w 0))]; [exact Hs|exact Hr|reflexivity|discriminate|reflexivity| |].
- rewrite <- Hasm. reflexivity.
- intros r H0 H1 H2 H3 H4 H5. rewrite <- Hasm. cbn [arun aexec aregs A0_of riscv_targetProof.A0_of]. regs_simp.
apply Hg; assumption.
Qed.

Lemma priced_binop_reg s1 s2 ms b r1 r2 r3 :
asm_step riscv_config s1 (Inst (Arith (Binop b r1 r2 (Reg r3)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (Binop b r1 r2 (Reg r3)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok reg_imm_ok two_reg_arith riscv_config implb] in Hok. and_facts Hok.
apply priced_alu with [ArithR (riscv_bop_r b (n2w r1, n2w r2, n2w r3))]; [exact Hs|exact Hr|destruct b; reflexivity|discriminate| | |].
- destruct b; reflexivity.
- rewrite <- Hasm. destruct b; reflexivity.
- intros r H0 H1 H2 H3 H4 H5. rewrite <- Hasm.
destruct b; cbn [arun aexec aregs A0_of riscv_targetProof.A0_of riscv_bop_r asmSem.asm inst arith_upd binop_upd upd_reg upd_pc set_regs
set_pc regs read_reg reg_imm]; regs_simp; fin_regs Hg.
Qed.

Lemma priced_binop_imm s1 s2 ms b r1 r2 w :
asm_step riscv_config s1 (Inst (Arith (Binop b r1 r2 (Imm w)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (Binop b r1 r2 (Imm w)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok two_reg_arith riscv_config implb] in Hok.
apply Bool.andb_true_iff in Hok as [Hok Himm]. and_facts Hok. apply imm_ok_range in Himm.
destruct b; match type of Himm with context [bool_decide ?P] =>
let v := eval vm_compute in (bool_decide P) in change (bool_decide P) with v in Himm end; cbv iota in Himm.
1,3,4,5: match goal with |- priced_encoding _ (Inst (Arith (Binop ?b _ _ _))) _ _ =>
apply priced_alu with [ArithI (riscv_bop_i b (n2w r1, n2w r2, w2w w))] end;
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|];
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm;
cbn [arun aexec aregs A0_of riscv_targetProof.A0_of riscv_bop_i asmSem.asm inst arith_upd binop_upd upd_reg upd_pc set_regs
set_pc regs read_reg reg_imm]; regs_simp; rewrite imm12_id by exact Himm; fin_regs Hg.
apply priced_alu with [ArithI (ADDI (n2w r1, n2w r2, word_2comp (w2w w)))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm.
cbn [arun aexec aregs A0_of riscv_targetProof.A0_of asmSem.asm inst arith_upd binop_upd upd_reg upd_pc set_regs
set_pc regs read_reg reg_imm]; regs_simp. rewrite imm12_neg by exact Himm. fin_regs Hg.
Qed.

Lemma priced_shift_imm s1 s2 ms sh r1 r2 w :
asm_step riscv_config s1 (Inst (Arith (asm.Shift sh r1 r2 (Imm w)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (asm.Shift sh r1 r2 (Imm w)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok two_reg_arith riscv_config implb] in Hok.
apply Bool.andb_true_iff in Hok as [Hok Himm]. apply Bool.andb_true_iff in Himm as [Hz Hw].
apply N.ltb_lt in Hw. change (dimindex 64) with 64 in Hw. and_facts Hok.
destruct sh.
1-3: match goal with |- priced_encoding _ (Inst (Arith (asm.Shift ?sh _ _ _))) _ _ =>
apply priced_alu with [Shift (riscv_sh sh (n2w r1, n2w r2, n2w (w2n w)))] end;
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|];
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp; rewrite w2n_n2w6 by exact Hw; fin_regs Hg.
assert (Hw0 : w2n w <> 0).
{ intros E. apply lemmas.w2n_eq_0 in E. subst w. cbn in Hz. discriminate Hz. }
apply priced_alu with [Shift (SRLI (temp_reg, n2w r2, n2w (w2n w)));
Shift (SLLI (n2w r1, n2w r2, n2w (64 - w2n w)));
ArithR (OR (n2w r1, n2w r1, temp_reg))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp.
rewrite !w2n_n2w6 by lia. fin_regs Hg.
apply ror_thm. lia.
Qed.

Lemma priced_shift_reg s1 s2 ms sh r1 r2 r3 :
asm_step riscv_config s1 (Inst (Arith (asm.Shift sh r1 r2 (Reg r3)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (asm.Shift sh r1 r2 (Reg r3)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok two_reg_arith riscv_config implb] in Hok. and_facts Hok.
assert (Hlt : w2n (s1.(regs) r3) < 64).
{ rewrite <- Hasm in Hf. cbn [asmSem.asm inst arith_upd assert set_failed upd_pc set_pc failed read_reg] in Hf.
apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff, N.ltb_lt in Hf. exact Hf. }
destruct sh.
1-3: match goal with |- priced_encoding _ (Inst (Arith (asm.Shift ?sh _ _ _))) _ _ =>
apply priced_alu with [Shift (riscv_shv sh (n2w r1, n2w r2, n2w r3))] end;
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|];
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp;
unfold word_lsl_bv, word_lsr_bv, word_asr_bv; rewrite ?w2n_ext6; fin_regs Hg;
rewrite N.mod_small by exact Hlt; reflexivity.
apply priced_alu with [ArithI (ORI (temp_reg, n2w 0, n2w 64)); ArithR (SUB (temp_reg, temp_reg, n2w r3));
Shift (SLL (temp_reg, n2w r2, temp_reg)); Shift (SRL (n2w r1, n2w r2, n2w r3));
ArithR (OR (n2w r1, n2w r1, temp_reg))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp.
unfold word_lsl_bv, word_lsr_bv, word_asr_bv; rewrite ?w2n_ext6. fin_regs Hg.
apply ror_reg, Hlt.
Qed.

Lemma priced_div s1 s2 ms r1 r2 r3 :
asm_step riscv_config s1 (Inst (Arith (Div r1 r2 r3))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (Div r1 r2 r3))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config] in Hok. and_facts Hok.
assert (Hq : bool_decide (s1.(regs) r3 = n2w 0) = false).
{ rewrite <- Hasm in Hf. cbn [asmSem.asm inst arith_upd assert set_failed upd_pc set_pc failed read_reg] in Hf.
apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff, Bool.negb_true_iff in Hf. exact Hf. }
apply priced_alu with [MulDiv (riscv.DIV (n2w r1, n2w r2, n2w r3))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp. rewrite !(Hg r3) by lia. rewrite Hq.
fin_regs Hg.
Qed.

Lemma priced_longmul s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (LongMul r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (LongMul r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with [MulDiv (MULHU (n2w r1, n2w r3, n2w r4)); MulDiv (MUL (n2w r2, n2w r3, n2w r4))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp. fin_regs Hg.
all: first [ rewrite <- mul_long_thm; change (dimword 64) with 18446744073709551616; reflexivity
| unfold word_mul; reflexivity ].
Qed.

Lemma priced_addcarry s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (AddCarry r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (AddCarry r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config two_reg_arith] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with (riscv_ast (Inst (Arith (AddCarry r1 r2 r3 r4))));
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp. fin_regs Hg.
- apply addcarry_flag.
- apply addcarry_sum.
Qed.

Lemma priced_addoverflow s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (AddOverflow r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (AddOverflow r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config two_reg_arith] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with (riscv_ast (Inst (Arith (AddOverflow r1 r2 r3 r4))));
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp. fin_regs Hg.
apply addovf_val.
Qed.

Lemma priced_suboverflow s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (SubOverflow r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (SubOverflow r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config two_reg_arith] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with (riscv_ast (Inst (Arith (SubOverflow r1 r2 r3 r4))));
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp. fin_regs Hg.
apply subovf_val.
Qed.

Lemma priced_const s1 s2 ms r i :
asm_step riscv_config s1 (Inst (Const r i)) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Const r i)) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok] in Hok. apply reg_ok_iff in Hok.
destruct (bool_decide (i = sw2sw (word_extract 11 0 i : word12))) eqn:E1.
{ eassert (Hl : riscv_ast (Inst (Const r i)) = _) by (cbn [riscv_ast]; rewrite E1; reflexivity).
apply priced_alu with (1 := Hs) (2 := Hr) (3 := Hl); [discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r' H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp.
apply bool_decide_spec in E1. rewrite (proj1 (proj2 (proj2 (lemmas.WORD_OR_CLAUSES _)))), <- E1. fin_regs Hg. }
destruct (fcp_index i 31) eqn:E4;
[destruct (bool_decide ((word_extract 63 32 i : word32) = word_2comp (n2w 1))) eqn:Em
|destruct (bool_decide ((word_extract 63 32 i : word32) = n2w 0)) eqn:Ez];
destruct (fcp_index (word_extract 31 0 i : word32) 11) eqn:E3;
try match goal with
| H : bool_decide (_ = word_2comp (n2w 1)) = false |- _ =>
destruct (fcp_index (word_1comp (word_extract 63 32 i : word32)) 11) eqn:E5
| H : bool_decide (_ = n2w 0) = false |- _ =>
destruct (fcp_index (word_extract 63 32 i : word32) 11) eqn:E6
end.
all: eassert (Hl : riscv_ast (Inst (Const r i)) = _)
by (cbn [riscv_ast]; rewrite E1; cbv iota; rewrite E4; rewrite ?Ez, ?Em;
rewrite ?Bool.andb_false_r; cbn [andb orb negb]; cbv iota;
unfold riscv_const32; rewrite ?E3, ?E5, ?E6; cbv iota; cbn [app]; reflexivity).
all: apply priced_alu with (1 := Hs) (2 := Hr) (3 := Hl); [discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
all: intros r' H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp; fin_regs Hg.
all: try fcp_to_wb E3; try fcp_to_wb E4; try fcp_to_wb E5; try fcp_to_wb E6.
all: repeat match goal with
| |- context [word_xor (sw2sw (word_concat (word_1comp (word_extract 31 12 ?w)) (n2w 0)))
(sw2sw (word_extract 11 0 ?w))] => rewrite (const32_xori w) by assumption
| |- context [word_add (sw2sw (word_concat (word_extract 31 12 ?w) (n2w 0)))
(sw2sw (word_extract 11 0 ?w))] => rewrite (const32_addi w) by assumption
end.
all: try change (w2n (n2w 32 : word6)) with 32.
all: lazymatch goal with
| |- word_or _ _ = _ => apply combine64_or; assumption
| |- word_xor _ _ = _ => apply combine64_xor; assumption
| |- sw2sw _ = _ => apply (const32_cond i); rewrite <- (wb_fcp i 31) in E4 by reflexivity; rewrite E4;
rewrite ?Ez, ?Em; rewrite ?Bool.andb_false_r; reflexivity
end.
Qed.

Lemma priced_mem s1 s2 ms m r1 r2 w :
asm_step riscv_config s1 (Inst (Mem m r1 (Addr r2 w))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Mem m r1 (Addr r2 w))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _).
cbn [asm_ok inst_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hok Hoff]. and_facts Hok.
assert (Hw : (-2048 <= w2i w <= 2047)%Z).
{ destruct m;
repeat match type of Hoff with context [list.MEM ?x ?l] =>
let v := eval vm_compute in (list.MEM x l) in change (list.MEM x l) with v in Hoff end;
cbv iota in Hoff; isa_simp Hoff;
unfold addr_offset_ok, hw_offset_ok, byte_offset_ok in Hoff; cbn [riscv_config addr_offset hw_offset byte_offset] in Hoff;
rewrite ?Bool.andb_true_iff in Hoff; try (match type of Hoff with _ /\ _ => destruct Hoff as [Hoff _] end); apply offset12, Hoff. }
set (ad := word_add (s1.(regs) r2) w).
assert (Had : word_add (rreg (aregs (A0_of s1 ms)) (n2w r2)) (sw2sw (w2w w : word12)) = ad).
{ cbn [aregs A0_of riscv_targetProof.A0_of]. regs_simp. rewrite Hg by lia. rewrite imm12_id by exact Hw. reflexivity. }
assert (Hpc4 : word_add s1.(pc) (n2w (LENGTH (riscv_enc (Inst (Mem m r1 (Addr r2 w)))))) = word_add s1.(pc) (n2w 4))
by (destruct m; reflexivity).
assert (Hb1 : bytes_in_memory s1.(pc) (riscv_encode (hd (ArithI (ADDI (n2w 0, n2w 0, n2w 0))) (riscv_ast (Inst (Mem m r1 (Addr r2 w))))))
s1.(mem) s1.(mem_domain)).
{ rewrite riscv_enc_flat in Hb. destruct m; cbn [riscv_ast riscv_memop MAP FLAT List.map List.concat hd] in Hb |- *;
rewrite app_nil_r in Hb; exact Hb. }
assert (Hal4 : aligned 2 (word_add s1.(pc) (n2w (4 * 1))) = true) by (apply aligned_add4, Hal).
pose proof Hasm as Hasm'. rewrite Hpc4 in Hasm'.
destruct m; cbn [riscv_ast riscv_memop hd] in Hb1;
first [ rewrite asm_Load in Hasm' | rewrite asm_Load8 in Hasm' | rewrite asm_Load16 in Hasm'
| rewrite asm_Load32 in Hasm' | rewrite asm_Store in Hasm' | rewrite asm_Store8 in Hasm'
| rewrite asm_Store16 in Hasm' | rewrite asm_Store32 in Hasm' ];
first [ destruct (load_facts _ _ _ _ _ _ _ Hbe Hasm' Hf) as (F1 & F2 & F3 & F4 & F5)
| destruct (store_facts _ _ _ _ _ _ _ Hbe Hasm' Hf) as (F1 & F2 & F3 & F4 & F5) ];
fold ad in F2, F3, F4, F5;
change (LOG2 8) with 3 in F4; change (LOG2 4) with 2 in F4; change (LOG2 2) with 1 in F4;
change (LOG2 1) with 0 in F4.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (Inst (Mem ?mm _ _)) _ _ =>
eapply (priced_sim s1 _ _ ms (riscv_ast (Inst (Mem mm r1 (Addr r2 w)))) Hs Hr (N.le_refl _)); [discriminate| |] end.
all: assert (Had' : word_add (rreg (riscv_targetProof.gregs (embedriscv_state ms)) (n2w r2)) (sw2sw (w2w w : word12)) = ad) by exact Had.
all: assert (Had'' : word_add (riscv_targetProof.gregs (embedriscv_state ms) (n2w r2)) (sw2sw (w2w w : word12)) = ad)
by (rewrite Hg by lia; rewrite imm12_id by exact Hw; reflexivity).
all: cbn [riscv_ast riscv_memop run_ok arun].
all: try (split; [reflexivity|split; [exact Hb1|split; [cbn [mem_ok aregs A0_of riscv_targetProof.A0_of]; rewrite ?Had'; first [exact F4|exact Logic.I]
|split; [cbn [acc_ok aregs A0_of riscv_targetProof.A0_of]; rewrite ?Had'; exact F5|cbn [aexec apc A0_of riscv_targetProof.A0_of]; exact Hal4]]]]).
all: unfold QA_of; cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of]; rewrite ?Had'.
all: split; [rewrite F1; reflexivity|split].
all: try (intros a Ha; rewrite F2; regs_simp; rewrite ?Had', ?Had'', ?(Hg r1) by lia;
lazymatch goal with |- ?x = ?x => reflexivity end).
all: intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5); rewrite F3; regs_simp; rewrite ?Had', ?Had''; fin_regs Hg.
Qed.

Lemma priced_alu_gen s1 i s2 ms l :
asm_step riscv_config s1 i s2 -> target_state_rel riscv_target s1 ms ->
riscv_ast i = l -> l <> [] -> forallb is_alu l = true ->
s2.(pc) = word_add s1.(pc) (n2w (LENGTH (riscv_enc i))) -> s2.(mem) = s1.(mem) ->
(forall r, r < 32 -> r <> 0 -> r <> 2 -> r <> 3 -> r <> 4 -> r <> 31 ->
aregs (arun (A0_of s1 ms) l) (n2w r) = s2.(regs) r) ->
priced_encoding s1 i s2 ms.
Proof.
intros Hs Hr Hl Hne Hall Hpc2 Hm Hregs.
destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & _ & Hasm & _).
pose proof Hs as (Hb & _).
destruct (alu_run s1 i s1.(mem_domain) l (A0_of s1 ms) Hal Hl Hne Hall Hb eq_refl eq_refl)
as (Hrun & Hpc & Hmem).
unfold A0_of in *.
apply (priced_sim s1 i s2 ms l Hs Hr ltac:(rewrite Hl; reflexivity) Hne Hrun).
split; [|split].
- rewrite Hpc, Hpc2. reflexivity.
- intros a Ha. rewrite Hmem, Hm. reflexivity.
- intros r Hr0 Hav. apply avoid_iff in Hav as (H0 & H2 & H3 & H4 & H31). apply Hregs; assumption.
Qed.

Lemma priced_loc s1 s2 ms r w :
asm_step riscv_config s1 (Loc r w) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Loc r w) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hok Hw]. apply reg_ok_iff in Hok.
apply loc_ok_range in Hw as [Hw _].
apply priced_alu_gen with (riscv_ast (Loc r w)); [exact Hs|exact Hr|reflexivity|discriminate|reflexivity
|rewrite <- Hasm; reflexivity|rewrite <- Hasm; reflexivity|].
intros r' H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp; fin_regs Hg.
rewrite <- lemmas.WORD_ADD_ASSOC. rewrite hi_lo by exact Hw. reflexivity.
Qed.

Lemma priced_jump s1 s2 ms a :
asm_step riscv_config s1 (Jump a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Jump a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _). cbn [asm_ok] in Hok. apply jump_off_ok in Hok as [Hw Ha].
rewrite riscv_enc_flat in Hb.
destruct (word_le min21 a && word_le a max21)%bool eqn:Er.
- assert (Hl : riscv_ast (Jump a) = [Branch (JAL (n2w 0, w2w (word_lsr a 1)))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 _].
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms [Branch (JAL (n2w 0, w2w (word_lsr a 1)))] Hs Hr ltac:(rewrite Hl; reflexivity)); [discriminate| |].
+ cbn [run_ok]. split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption.
rewrite <- Hasm. cbn [asmSem.asm jump_to_offset upd_pc set_pc pc mem regs]. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. apply Hg; lia.
- assert (Hl : riscv_ast (Jump a) = [ArithI (AUIPC (temp_reg, word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20));
Branch (JALR (n2w 0, temp_reg, word_extract 11 0 a : word12))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 Hb]. apply bytes1 in Hb as [Hb1 _].
assert (Hlen : LENGTH (riscv_enc (Jump a)) = 8) by (rewrite riscv_enc_flat, Hl; reflexivity).
assert (Ht : word_and (word_add (word_add s1.(pc) (sw2sw (word_concat (word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20) (n2w 0 : word12) : word32)))
(sw2sw (word_extract 11 0 a : word12))) (sw2sw (n2w 2 : word2)) = word_add s1.(pc) a).
{ rewrite <- lemmas.WORD_ADD_ASSOC, hi_lo by exact Hw. apply and_m2.
apply (word_bit0_aligned _ 2); [apply aligned_add; assumption|lia]. }
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms (riscv_ast (Jump a)) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |].
+ cbn [run_ok]. split; [split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]]|split].
* cbn [aexec apc A0_of riscv_targetProof.A0_of]. apply (aligned_add4 _ 1), Hal.
* split; [reflexivity|]. cbn [aexec apc A0_of riscv_targetProof.A0_of]. exact (pcs_in (Jump a) _ 1 ltac:(rewrite Hlen; lia)).
* split; [reflexivity|split; [exact Hb1|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc aregs A0_of riscv_targetProof.A0_of]. unfold temp_reg. regs_simp. rewrite Ht. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. unfold temp_reg. regs_simp. rewrite Ht.
rewrite <- Hasm. cbn [asmSem.asm jump_to_offset upd_pc set_pc pc mem regs]. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. apply Hg; lia.
Qed.

Lemma priced_call s1 s2 ms a :
asm_step riscv_config s1 (Call a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Call a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & Hlr & _). cbn [link_reg riscv_config] in Hlr.
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [_ Hok]. apply jump_off_ok in Hok as [Hw Ha].
rewrite riscv_enc_flat in Hb.
destruct (word_le min21 a && word_le a max21)%bool eqn:Er.
- assert (Hl : riscv_ast (Call a) = [Branch (JAL (n2w 1, w2w (word_lsr a 1)))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
assert (Hlen : LENGTH (riscv_enc (Call a)) = 4) by (rewrite riscv_enc_flat, Hl; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 _].
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms [Branch (JAL (n2w 1, w2w (word_lsr a 1)))] Hs Hr ltac:(rewrite Hl; reflexivity)); [discriminate| |].
+ cbn [run_ok]. split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption.
rewrite <- Hasm, Hlen. cbn [asmSem.asm jump_to_offset upd_pc upd_reg set_regs set_pc pc mem regs lr].
rewrite Hlr. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. fin_regs Hg.
- assert (Hl : riscv_ast (Call a) = [ArithI (AUIPC (n2w 1, word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20));
Branch (JALR (n2w 1, n2w 1, word_extract 11 0 a : word12))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 Hb]. apply bytes1 in Hb as [Hb1 _].
assert (Hlen : LENGTH (riscv_enc (Call a)) = 8) by (rewrite riscv_enc_flat, Hl; reflexivity).
assert (Ht : word_and (word_add (word_add s1.(pc) (sw2sw (word_concat (word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20) (n2w 0 : word12) : word32)))
(sw2sw (word_extract 11 0 a : word12))) (sw2sw (n2w 2 : word2)) = word_add s1.(pc) a).
{ rewrite <- lemmas.WORD_ADD_ASSOC, hi_lo by exact Hw. apply and_m2.
apply (word_bit0_aligned _ 2); [apply aligned_add; assumption|lia]. }
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms (riscv_ast (Call a)) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |].
+ cbn [run_ok]. split; [split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]]|split].
* cbn [aexec apc A0_of riscv_targetProof.A0_of]. apply (aligned_add4 _ 1), Hal.
* split; [reflexivity|]. cbn [aexec apc A0_of riscv_targetProof.A0_of]. exact (pcs_in (Call a) _ 1 ltac:(rewrite Hlen; lia)).
* split; [reflexivity|split; [exact Hb1|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc aregs A0_of riscv_targetProof.A0_of]. regs_simp. rewrite Ht. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. regs_simp. rewrite Ht.
rewrite <- Hasm, Hlen. cbn [asmSem.asm jump_to_offset upd_pc upd_reg set_regs set_pc pc mem regs lr].
rewrite Hlr. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. fin_regs Hg.
rewrite add_n2w_add. reflexivity.
Qed.

Lemma priced_jumpreg s1 s2 ms r :
asm_step riscv_config s1 (JumpReg r) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (JumpReg r) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _ & _ & Halign & _). cbn [code_alignment riscv_config] in Halign.
cbn [asm_ok] in Hok. apply reg_ok_iff in Hok.
assert (Har : aligned 2 (s1.(regs) r) = true).
{ rewrite <- Hasm in Hf. cbn [asmSem.asm upd_pc set_pc assert set_failed failed read_reg] in Hf.
rewrite Halign in Hf. apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff in Hf. exact Hf. }
rewrite riscv_enc_flat in Hb. cbn [riscv_ast] in Hb. apply bytes1 in Hb as [Hb0 _].
assert (Ht : word_and (word_add (rreg (riscv_targetProof.gregs (embedriscv_state ms)) (n2w r)) (sw2sw (n2w 0 : word12))) (sw2sw (n2w 2 : word2)) = s1.(regs) r).
{ regs_simp. rewrite Hg by lia. change (sw2sw (n2w 0 : word12) : word64) with (n2w 0 : word64).
rewrite add_n2w_0. apply and_m2. apply (word_bit0_aligned _ 2); [exact Har|lia]. }
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms (riscv_ast (JumpReg r)) Hs Hr (N.le_refl _)); cbn [riscv_ast]; [discriminate| |].
- cbn [run_ok]. split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc aregs A0_of riscv_targetProof.A0_of]. rewrite Ht. exact Har.
- unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. rewrite Ht.
rewrite <- Hasm. cbn [asmSem.asm upd_pc set_pc assert set_failed pc mem regs read_reg].
split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. apply Hg; lia.
Qed.

Lemma priced_jc_reg s1 s2 ms c r1 r2 a :
asm_step riscv_config s1 (JumpCmp c r1 (Reg r2) a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (JumpCmp c r1 (Reg r2) a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _).
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hoff Hok].
unfold cmp_ok, reg_imm_ok in Hok.
apply cjump_ok in Hoff as [Hw Ha]. and_facts Hok.
rewrite riscv_enc_flat in Hb.
destruct (word_le (word_2comp (n2w 4092)) a && word_le a (n2w 4095))%bool eqn:Er.
- pose proof (near_range a Er) as Hn.
destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); rewrite ?add_n2w_44 in *.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) (s1.(regs) r2)) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ => unfold A0_of in *; apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |] end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia.
all: rewrite ?ge_lt, ?hs_lo; cbn [word_cmp] in Ec; rewrite ?Ec; cbv iota.
all: rewrite ?off12_0, ?off12_2 by assumption; rewrite ?add_sub_k, ?add_n2w_44.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite Ec;
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
- destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); addr_norm.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) (s1.(regs) r2)) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
lazymatch goal with
| |- context [JumpCmp NotEqual _ _ _] => idtac
| |- context [JumpCmp NotLess _ _ _] => idtac
| |- context [JumpCmp NotLower _ _ _] => idtac
| |- context [JumpCmp NotTest _ _ _] => idtac
| _ => idtac end;
lazymatch type of Ec with
| _ = true => apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |]
| _ = false => apply (priced_sim s1 _ s2 ms (removelast (riscv_ast ii)) Hs Hr ltac:(rewrite Hl; vm_compute; congruence)); rewrite Hl; cbn [removelast]; [discriminate| |]
end end.
all: cbn [word_cmp] in Ec;
try lazymatch type of Ec with
| negb _ = true => apply Bool.negb_true_iff in Ec
| negb _ = false => apply Bool.negb_false_iff in Ec end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia.
all: rewrite ?ge_lt, ?hs_lo; rewrite ?Ec; cbn [negb]; cbv iota.
all: sub_norm; rewrite ?(off20 a 2), ?(off20 a 4) by (first [assumption|lia]); sub_norm.
all: try change (word_lsl (sw2sw (n2w 4 : word12) : word64) 1) with (n2w 8 : word64).
all: rewrite ?add_sub_k; addr_norm; rewrite ?add_sub_k.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite ?Ec; cbn [negb];
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
Qed.

Lemma priced_jc_imm s1 s2 ms c r1 i a :
asm_step riscv_config s1 (JumpCmp c r1 (Imm i) a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (JumpCmp c r1 (Imm i) a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _).
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hoff Hok].
unfold cmp_ok, reg_imm_ok in Hok.
apply cjump_ok in Hoff as [Hw Ha]. apply Bool.andb_true_iff in Hok as [Hok Hi].
apply imm_cmp_ok in Hi. apply reg_ok_iff in Hok.
rewrite riscv_enc_flat in Hb.
destruct (word_le (word_2comp (n2w 4092)) a && word_le a (n2w 4095))%bool eqn:Er.
- pose proof (near_range a Er) as Hn.
destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); rewrite ?add_n2w_44 in *.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) i) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ => unfold A0_of in *; apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |] end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia;
rewrite ?imm12_id by exact Hi; rewrite ?(proj1 (proj2 (proj2 (lemmas.WORD_OR_CLAUSES _)))).
all: rewrite ?ge_lt, ?hs_lo; cbn [word_cmp] in Ec; rewrite ?Ec; cbv iota.
all: rewrite ?off12_0, ?off12_2 by assumption; rewrite ?add_sub_k, ?add_n2w_44.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite Ec;
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
- destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); addr_norm.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) i) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
lazymatch goal with
| |- context [JumpCmp NotEqual _ _ _] => idtac
| |- context [JumpCmp NotLess _ _ _] => idtac
| |- context [JumpCmp NotLower _ _ _] => idtac
| |- context [JumpCmp NotTest _ _ _] => idtac
| _ => idtac end;
lazymatch type of Ec with
| _ = true => apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |]
| _ = false => apply (priced_sim s1 _ s2 ms (removelast (riscv_ast ii)) Hs Hr ltac:(rewrite Hl; vm_compute; congruence)); rewrite Hl; cbn [removelast]; [discriminate| |]
end end.
all: cbn [word_cmp] in Ec;
try lazymatch type of Ec with
| negb _ = true => apply Bool.negb_true_iff in Ec
| negb _ = false => apply Bool.negb_false_iff in Ec end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia;
rewrite ?imm12_id by exact Hi; rewrite ?(proj1 (proj2 (proj2 (lemmas.WORD_OR_CLAUSES _)))).
all: rewrite ?ge_lt, ?hs_lo; rewrite ?Ec; cbn [negb]; cbv iota.
all: sub_norm; rewrite ?(off20 a 2), ?(off20 a 4) by (first [assumption|lia]); sub_norm.
all: try change (word_lsl (sw2sw (n2w 4 : word12) : word64) 1) with (n2w 8 : word64).
all: rewrite ?add_sub_k; addr_norm; rewrite ?add_sub_k.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite ?Ec; cbn [negb];
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
Qed.

Lemma priced_all s1 i s2 ms :
asm_step riscv_config s1 i s2 -> target_state_rel riscv_target s1 ms -> priced_encoding s1 i s2 ms.
Proof.
intros Hs Hr.
destruct i as [ii| a | c r ri a | a | r | r a].
- destruct ii as [| r w | ar | m r [r2 w] | f].
+ apply priced_skip; assumption.
+ apply priced_const; assumption.
+ destruct ar as [b r1 r2 [r3|w]|sh r1 r2 [r3|w]|r1 r2 r3|r1 r2 r3 r4|r1 r2 r3 r4 r5|r1 r2 r3 r4|r1 r2 r3 r4|r1 r2 r3 r4].
* apply priced_binop_reg; assumption.
* apply priced_binop_imm; assumption.
* apply priced_shift_reg; assumption.
* apply priced_shift_imm; assumption.
* apply priced_div; assumption.
* apply priced_longmul; assumption.
* exfalso. destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & Hok & _).
cbn [asm_ok inst_ok arith_ok] in Hok. isa_simp Hok. discriminate Hok.
* apply priced_addcarry; assumption.
* apply priced_addoverflow; assumption.
* apply priced_suboverflow; assumption.
+ apply priced_mem; assumption.
+ exfalso. destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & Hok & _).
cbn [asm_ok inst_ok] in Hok. destruct f; cbn [fp_ok] in Hok; unfold fp_reg_ok in Hok;
cbn [fp_reg_count riscv_config] in Hok; rewrite ?ltb0, ?Bool.andb_false_r in Hok; discriminate Hok.
- apply priced_jump; assumption.
- destruct ri; [apply priced_jc_reg|apply priced_jc_imm]; assumption.
- apply priced_call; assumption.
- apply priced_jumpreg; assumption.
- apply priced_loc; assumption.
Qed.
End Qz20a.

Module Qz20b.
Import Base.
Import arithmetic.
Import words alignment byte.

Import list.
Import list_to_set.
Import rich_list.
Import option pair.
Import pred_set.
Import alist.
Import relation.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm asmSem asmProps.

Import targetSem.

Import targetProps.

Import SubmissionModel.
Import Configuration TargetProperties.
Import Submission BootstrapComposition BootstrapEvaluator BootstrapSteps.
Import Qz209 Qz20a.
Open Scope N_scope.


(** A costed evaluator edge retains both evaluator equations used by
    lab_to_target, even when the interference sequence is shifted. *)
Theorem encoded_evaluator_step {F} (c : machine_config 64 ReducedTypes.riscv_state RiscVProjection)
(s1 : asm_state 64) ms1 (io : ffi_state F) i :
target c = riscvTarget ->
encoder_correct c.(target) /\
prog_addresses c = mem_domain s1 /\
ffi_entry_pcs_disjoint c s1 (LENGTH (encode (config c.(target)) i)) /\
interference_ok c.(next_interfer) (proj c.(target) s1.(mem_domain)) /\
asm_step (config c.(target)) s1 i
(asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) /\
target_state_rel c.(target) s1 ms1 ->
let s2 := asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1 in
exists l ms2, l <= LENGTH (riscv_target.riscv_ast i) /\ forall k,
evaluate c io (k+l) ms1 = evaluate (shift_interfer l c) io k ms2 /\
find_next_interference c io (k+l) ms1 = find_next_interference (shift_interfer l c) io k ms2 /\
target_state_rel c.(target) s2 ms2 /\ l <> 0.
Proof.
intros Et [[Hok _] [Hdm [Hdis [Hint [Hstep Hrel]]]]] s2.
assert (priced : priced_encoding s1 i s2 ms1).
{ unfold s2; rewrite Et. apply Qz20a.priced_all; rewrite Et in Hstep,Hrel; assumption. }
destruct priced as [n [bound Hn]]. cbv zeta in Hn. rewrite <- Et in Hn.
pose proof Hstep as (Hb & _ & _ & _ & _ & _ & Hasm_ok).
assert (Hne : encode (config c.(target)) i <> []).
{ apply enc_ok_not_empty. split; [exact (proj1 Hok)|exact Hasm_ok]. }
assert (Hlen : 0 < LENGTH (encode (config c.(target)) i)).
{ destruct (encode (config c.(target)) i); [contradiction|cbn [LENGTH]; lia]. }
destruct Hrel as (Rok & Rpc & Rmem & Rregs & Rfp).
destruct (evaluate_EQ_evaluate_lemma n ms1 c s1.(mem_domain) i s1.(pc) s2 io) as [ms2 H].
{ split; [|split; [exact Rok|split; [exact Hdm|split; [exact Hint|split; [|split; [|split; [|split]]]]]]].
- rewrite Rpc, Hdm. split.
+ pose proof (bytes_in_memory_in_domain _ _ _ _ 0 (conj Hb Hlen)) as Hd.
rewrite (proj1 lemmas.WORD_ADD_0) in Hd. exact Hd.
+ intros Hm. unfold ffi_entry_pcs_disjoint in Hdis. rewrite DISJOINT_ALT in Hdis.
apply (Hdis _ Hm). exists 0. rewrite (proj1 lemmas.WORD_ADD_0). split; [reflexivity|exact Hlen].
- intros s ms (H1 & _). exact H1.
- intros m1 m2 E. destruct (proj2 Hok m1 m2 s1 E) as (_ & E1 & E2 & E3).
split; [exact E1|split; [exact E2|exact E3]].
- intros env Henv.
destruct (Hn (fun k => env (n - k))) as [Ha _].
{ intros j ms. apply Henv. }
revert Ha. apply asserts_WEAKEN. intros j Hj. split; [|intros P; exact P].
apply functional_extensionality; intros x. cbn beta. f_equal. lia.
- destruct (Hn c.(next_interfer)) as [_ Ha2]; [exact Hint|].
exact Ha2.
- exists 0. rewrite N.mul_0_l, (proj1 lemmas.WORD_ADD_0). split; [exact Rpc|split; [exact Hlen|]].
apply (bytes_in_memory_DIFF _ c.(prog_addresses) (set c.(ffi_entry_pcs))).
split; [reflexivity|split; [|exact Hdis]].
apply (bytes_in_memory_change_mem _ _ s1.(mem)). split; [rewrite Hdm; exact Hb|].
intros m Hm. symmetry. apply Rmem.
exact (bytes_in_memory_in_domain _ _ _ _ m (conj Hb Hm)). }

exists (n+1),ms2. split; [exact bound|]. intros k.
destruct (H k) as [E [E' R]]. split; [exact E|]. split; [exact E'|]. split; [exact R|lia].
Qed.
(** Preserve the encoder's dynamic instruction count through the evaluator
    bridge. An untaken long branch can use fewer instructions than its image. *)
Theorem priced_evaluator {F} (io : ffi_state F) s1 ms1 (i : asm.asm 64) :
let c := machineConfig baselineSubmission in
let s2 := after s1 i in
prog_addresses c = mem_domain s1 ->
ffi_entry_pcs_disjoint c s1 (LENGTH (riscv_target.riscv_enc i)) ->
asm_step riscv_target.riscv_config s1 i s2 ->
target_state_rel riscvTarget s1 ms1 ->
exists cost ms2, cost <= LENGTH (riscv_target.riscv_ast i) /\
ClockShift c io cost ms1 ms2 /\ target_state_rel riscvTarget s2 ms2.
Proof.
intros c s2 Hdm Hdis Hstep Hrel.
destruct (encoded_evaluator_step c s1 ms1 io i eq_refl) as [n [ms2 [bound E]]].
{ split; [exact ReducedEncoderCases.reduced_riscv_encoder_correct|].
split; [exact Hdm|]. split; [exact Hdis|].
split; [apply identity_interference_ok|auto]. }
exists n,ms2. split; [exact bound|]. split.
- intros k. rewrite (proj1 (E k)),identity_interference_shift by reflexivity. reflexivity.
- exact (proj1 (proj2 (proj2 (E 0)))).
Qed.
End Qz20b.

Module Qz20c.
Import Base.
Import arithmetic.
Import words alignment byte.

Import list.
Import list_to_set.
Import rich_list.
Import option pair.
Import pred_set.
Import alist.
Import relation.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm asmSem asmProps.

Import targetSem.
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
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic.

Import ReducedTypes Configuration.
Import Qz20b.
Open Scope N_scope.
Section Padding.
Context {Ffi : Type}.
Theorem priced_padding : forall n (s1 : asm_state 64) (ms1 : riscv_state) (c : machine_config 64 riscv_state RiscVProjection)
(io : ffi_state Ffi),
target c = riscvTarget ->
encoder_correct c.(target) /\
c.(prog_addresses) = s1.(asmSem.mem_domain) /\
ffi_entry_pcs_disjoint c s1
(n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip))) /\
interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
bytes_in_memory s1.(asmSem.pc)
(FLAT (REPLICATE n (encode (asmProps.config c.(target)) (Inst asm.Skip)))) s1.(asmSem.mem)
s1.(asmSem.mem_domain) /\
(match asm.link_reg (asmProps.config c.(target)) with NONE => True | SOME r => s1.(asmSem.lr) = r end) /\
(s1.(asmSem.be) = big_endian (asmProps.config c.(target))) /\
s1.(asmSem.align) = code_alignment (asmProps.config c.(target)) /\ ~ s1.(asmSem.failed) /\
target_state_rel c.(target) s1 ms1 ->
exists l ms2, l <= n /\ forall k,
targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
find_next_interference c io (k + l) ms1 =
find_next_interference (shift_interfer l c) io k ms2 /\
target_state_rel c.(target)
(asmSem.upd_pc
(s1.(asmSem.pc) +
n2w (n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip)))) s1)
ms2.
Proof.
induction n as [|n IH] using N.peano_ind;
intros s1 ms1 c io Et (Henc & Hdom & Hdis & Hint & Hb & Hlr & Hbe & Hal & Hf & Hrel).
- exists 0%N, ms1. split; [lia|]. intros k. rewrite shift_interfer_0, N.add_0_r. unfold I.
split; [reflexivity|split; [reflexivity|]].
rewrite N.mul_0_l, (proj1 WORD_ADD_0), upd_pc_with_pc. exact Hrel.
- set (cfg := asmProps.config c.(target)) in *.
set (sk := encode cfg (Inst asm.Skip)) in *.
rewrite (proj2 (REPLICATE_thm n sk)) in Hb. cbn [FLAT concat] in Hb.
apply bytes_in_memory_APPEND in Hb as [Hb1 Hb2].
destruct (encoded_evaluator_step c s1 ms1 io (Inst asm.Skip) Et) as (l & ms2 & Bound & Hl).
{ split; [exact Henc|split; [exact Hdom|split; [|split; [exact Hint|split; [|exact Hrel]]]]].
- apply (ffi_entry_pcs_disjoint_LENGTH_shorter c s1 (SUC n * LENGTH sk)).
split; [exact Hdis|]. fold cfg sk. lia.
- unfold asm_step. fold cfg sk. split; [exact Hb1|]. split; [exact Hlr|].
split; [exact Hbe|]. split; [exact Hal|]. split; [reflexivity|].
split; [exact Hf|]. apply asm_Skip_ok. }
fold cfg sk in Hl.
destruct (IH (asmSem.upd_pc (s1.(asmSem.pc) + n2w (LENGTH sk)) s1) ms2
(shift_interfer l c) io Et) as (l' & ms2' & Bound' & Hl').
{ rewrite shift_interfer_target. fold cfg sk.
split; [exact Henc|]. split; [exact Hdom|].
split.
{ unfold ffi_entry_pcs_disjoint in *. rewrite DISJOINT_ALT in *.
intros x Hx (a0 & -> & Ha). apply (Hdis _ Hx).
exists (LENGTH sk + a0)%N. cbn [asmSem.upd_pc asmSem.set_pc asmSem.pc].
split; [|lia]. rewrite <- WORD_ADD_ASSOC, word_add_n2w. reflexivity. }
split; [intros i ms; apply Hint|].
split; [exact Hb2|]. split; [exact Hlr|]. split; [exact Hbe|].
split; [exact Hal|]. split; [exact Hf|].
destruct (Hl 0%N) as (_ & _ & H & _). exact H. }
exists (l' + l)%N, ms2'. split; [change (l <= 1) in Bound; lia|]. intros k.
destruct (Hl (k + l')%N) as (E1 & E2 & _ & _).
destruct (Hl' k) as (E1' & E2' & E3').
rewrite shift_interfer_target in E3'. fold cfg sk in E3'.
rewrite shift_interfer_intro in E1', E2'.
rewrite N.add_assoc, E1, E2, E1', E2'. split; [reflexivity|split; [reflexivity|]].
revert E3'. unfold asmSem.upd_pc, asmSem.set_pc; cbn [asmSem.pc asmSem.regs asmSem.fp_regs
asmSem.mem asmSem.mem_domain asmSem.lr asmSem.align asmSem.be asmSem.failed].
match goal with |- target_state_rel _ ?x _ -> target_state_rel _ ?y _ =>
replace y with x; [exact (fun H => H)|] end.
f_equal. word_arith.
Qed.

Theorem priced_padded_instruction : forall (c : machine_config 64 riscv_state RiscVProjection) (s1 : asm_state 64) ms1
(io : ffi_state Ffi) i s2 bytes,
target c = riscvTarget ->
encoder_correct c.(target) /\
c.(prog_addresses) = s1.(asmSem.mem_domain) /\
ffi_entry_pcs_disjoint c s1 (LENGTH bytes) /\
interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
bytes_in_memory s1.(asmSem.pc) bytes s2.(asmSem.mem) s1.(asmSem.mem_domain) /\
asm_step_nop bytes (asmProps.config c.(target)) s1 i s2 /\
s2 = asm i (s1.(asmSem.pc) + n2w (LENGTH bytes))%w s1 /\
target_state_rel c.(target) s1 ms1 /\
(forall x, i <> asm.Call x) ->
exists l ms2, 4*l <= LENGTH bytes /\ forall k,
targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
find_next_interference c io (k + l) ms1 =
find_next_interference (shift_interfer l c) io k ms2 /\
target_state_rel c.(target) s2 ms2 /\ l <> 0%N.
Proof.
intros c s1 ms1 io i s2 bytes Et (Henc & Hdom & Hdis & Hint & Hb2 & Hnop & Hs2 & Hrel & Hcall).
destruct Hnop as (Hb & Hen & Hlr & Hbe & Hal & _ & Hf & Hok).
subst s2.
set (cfg := asmProps.config c.(target)) in *.
apply enc_with_nop_thm in Hen as [n Hbytes].
set (ei := encode cfg i) in *. set (sk := encode cfg (Inst asm.Skip)) in *.
rewrite Hbytes in Hb. apply bytes_in_memory_APPEND in Hb as [Hb1 _].
destruct (encoded_evaluator_step c s1 ms1 io i Et) as (l & ms2 & Bound & Hl).
{ split; [exact Henc|]. split; [exact Hdom|]. split.
{ apply (ffi_entry_pcs_disjoint_LENGTH_shorter c s1 (LENGTH bytes)).
split; [exact Hdis|]. rewrite Hbytes, LENGTH_app. fold cfg ei. lia. }
split; [exact Hint|]. split; [|exact Hrel].
unfold asm_step. fold cfg ei. split; [exact Hb1|]. split; [exact Hlr|].
split; [exact Hbe|]. split; [exact Hal|]. split; [reflexivity|].
split; [|exact Hok].
rewrite (asm_failed_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH bytes))%w). exact Hf. }
assert (Elen : LENGTH ei = 4*LENGTH (riscv_target.riscv_ast i)).
{ unfold ei,cfg. rewrite Et. apply riscv_targetProof.len_enc_ast. }
assert (Slen : LENGTH sk = 4) by (unfold sk,cfg; rewrite Et; reflexivity).
assert (total : LENGTH bytes = LENGTH ei + n*LENGTH sk).
{ rewrite Hbytes,LENGTH_app,LENGTH_FLAT_REPLICATE. reflexivity. }
fold cfg ei in Hl.
destruct (asm_pc_cases i s1 Hcall) as [Hind|Hupd].
- exists l, ms2. split; [lia|]. intros k. destruct (Hl k) as (E1 & E2 & E3 & E4).
split; [exact E1|]. split; [exact E2|]. split; [|exact E4].
rewrite (Hind _ (s1.(asmSem.pc) + n2w (LENGTH ei))%w). exact E3.
- set (smid := asm i (s1.(asmSem.pc) + n2w (LENGTH ei))%w s1) in *.
destruct (asm_consts i (s1.(asmSem.pc) + n2w (LENGTH ei))%w s1) as (Cbe & Clr & Cal & Cdom).
fold smid in Cbe, Clr, Cal, Cdom.
assert (Hpc : smid.(asmSem.pc) = (s1.(asmSem.pc) + n2w (LENGTH ei))%w).
{ unfold smid. rewrite (Hupd (s1.(asmSem.pc) + n2w (LENGTH ei))%w). reflexivity. }
destruct (priced_padding n smid ms2 (shift_interfer l c) io Et) as (l' & ms2' & Bound' & Hl').
{ rewrite shift_interfer_target. fold cfg sk.
split; [exact Henc|]. split; [rewrite Cdom; exact Hdom|].
split.
{ unfold ffi_entry_pcs_disjoint in *. rewrite DISJOINT_ALT in *.
intros x Hx (a0 & -> & Ha). apply (Hdis _ Hx).
exists (LENGTH ei + a0)%N. rewrite Hpc.
split; [rewrite <- WORD_ADD_ASSOC, word_add_n2w; reflexivity|].
rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. fold ei sk. lia. }
split; [rewrite Cdom; intros j ms; apply Hint|].
split.
{ rewrite Hbytes in Hb2. apply bytes_in_memory_APPEND in Hb2 as [_ Hb2].
rewrite Hpc, Cdom. fold ei sk in Hb2.
rewrite (asm_mem_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH ei))%w) in Hb2.
exact Hb2. }
split; [rewrite Clr; exact Hlr|]. split; [rewrite Cbe; exact Hbe|].
split; [rewrite Cal; exact Hal|].
split; [unfold smid; rewrite (asm_failed_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH bytes))%w); exact Hf|].
destruct (Hl 0%N) as (_ & _ & H & _). exact H. }
exists (l' + l)%N, ms2'. split; [lia|]. intros k.
destruct (Hl (k + l')%N) as (E1 & E2 & _ & E4).
destruct (Hl' k) as (E1' & E2' & E3').
rewrite shift_interfer_target in E3'. fold cfg sk in E3'.
rewrite shift_interfer_intro in E1', E2'.
rewrite N.add_assoc, E1, E2, E1', E2'. split; [reflexivity|split; [reflexivity|]].
split; [|lia].
revert E3'. rewrite Hpc. unfold smid.
rewrite (Hupd (s1.(asmSem.pc) + n2w (LENGTH ei))%w), (Hupd (s1.(asmSem.pc) + n2w (LENGTH bytes))%w).
unfold asmSem.upd_pc, asmSem.set_pc; cbn [asmSem.pc asmSem.regs asmSem.fp_regs
asmSem.mem asmSem.mem_domain asmSem.lr asmSem.align asmSem.be asmSem.failed].
match goal with |- target_state_rel _ ?x _ -> target_state_rel _ ?y _ =>
replace y with x; [exact (fun H => H)|] end.
f_equal. rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. fold ei sk. word_arith.
Qed.
End Padding.
End Qz20c.

Module LabPrice.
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
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm.
Import ReducedTypes Configuration ReducedEncoderCases.
Import Qz20b Qz20c.

(** Dynamic cost for one Lab transition. The next state keeps the compiler
    simulation invariant, so costs can be added on the path actually taken. *)
Section LabPrice.
Context {Ffi : Type}.
Definition lab_edge (weight : N) p code2 labs (s t : labSem.state 64 config Ffi) :=
forall (mc : machine_config 64 riscv_state RiscVProjection) a ms,
target mc = riscvTarget -> oracle_tie mc ms s ->
state_rel (mc,(code2,(labs,p))) s a ms ->
exists cost a' ms', cost <= weight /\
(forall k, targetSem.evaluate mc (ffi s) (k+cost) ms =
targetSem.evaluate (shift_interfer cost mc) (ffi t) k ms') /\
oracle_tie (shift_interfer cost mc) ms' t /\
state_rel (shift_interfer cost mc,(code2,(labs,p))) t a' ms'.

Definition layout_price code2 pc :=
(pos_val (a:=64) (pc+1) 0 code2 - pos_val pc 0 code2)/4.

Theorem inst_price p code2 labs (s1 : labSem.state 64 config Ffi) i bytes len :
clock s1 <> 0 -> asm_fetch s1 = SOME (Asm (Asmi (Inst i)) bytes len) ->
~ failed (asm_inst i s1) ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock (asm_inst i s1))).
Proof.
intros Hc Hf Hfail mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_Inst mc_conf s1 t1 code2 labs ffis p i bytes len
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (bytes' & He & Hbm & Hbm' & Hpv & Hok).
destruct (Inst_lemma mc_conf code2 labs p i s1 t1 ms1 ms1 bytes' (conj Hfail (conj R Hpv)))
as (Hfi & Hmi & _).
set (t1' := asm (Inst i) (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
assert (Hdis : ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes')).
{ apply (IMP_ffi_entry_pcs_disjoint_Asm s1 mc_conf code2 labs ffis (Asmi (Inst i)) bytes len p).
split; [exact (sr_code_similar R0)|]. split; [exact (sr_all_enc_ok R0)|].
split; [exact (asm_fetch_aux_of _ _ Hf)|]. split; [intros op re a0 E; discriminate E|].
split; [exact (sr_share_mem_domain_code_rel R0)|]. split; [exact Hbm'|].
split; [rewrite Hpv; apply N.add_comm|exact (sr_pc R0)]. }
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) (Inst i) t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split.
{ rewrite (sr_pc R0). apply (bytes_in_mem_IMP_memory _ (mem_domain s1) (asmSem.mem t1)).
- intros a0 Ha0. symmetry. apply Hmi, Ha0.
- exact Hbm'. }
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hfi|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros x E; discriminate E. }
destruct (asm_inst_consts i s1) as (Cpc & Ccode & Cclock & Cffi & Cio & Ciofp & Ccc & Cccfp & _).

exists l,t1',ms2. split.
- unfold layout_price; rewrite Hpv. apply N.div_le_lower_bound; lia.
- split.
+ intros k. lst_cbn. rewrite Cffi. exact (proj1 (Hl k)).
+ split.
* apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; assumption.
* apply state_rel_shift_interfer.
destruct (Inst_lemma mc_conf code2 labs p i s1 t1 ms1 ms2 bytes' (conj Hfail (conj R Hpv)))
as (_ & _ & Hsr).
apply Hsr. exact (proj1 (proj2 (proj2 (Hl 0)))).
Qed.

Theorem jumpreg_price p code2 labs (s1 : labSem.state 64 config Ffi) r1 bytes len l1 l2 x :
asm_fetch s1 = SOME (Asm (Asmi (JumpReg r1)) bytes len) ->
read_reg r1 s1 = Loc l1 l2 -> loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge 1 p code2 labs s1 (upd_pc x (dec_clock s1)).
Proof.
intros Hf Hr Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
assert (Hreg : asmSem.regs t1 r1 = (p + n2w (pos_val x 0 code2))%w).
{ pose proof (sr_regs R0 r1) as E. rewrite Hr in E. cbn [word_loc_val] in E.
rewrite (sr_loc_to_pc R0 _ _ _ Hx) in E. injection E as E. symmetry. exact E. }
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hok & Hbm & _ & _ & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| b bytes2 len2 |]; cbn in Hsim; try contradiction. subst b.
destruct Hok as (He & _ & Hasm_ok). cbn [cbw_to_asm] in He, Hasm_ok.
apply enc_with_nop_thm in He as [n Hb2]. cbn [line_bytes] in Hbm, Hdis.
rewrite Hb2 in Hbm, Hdis. apply bytes_in_memory_APPEND in Hbm as [Hbm _].
set (t1' := asm (JumpReg r1) (asmSem.pc t1 + n2w (LENGTH (encode cfg (JumpReg r1))))%w t1).
assert (Hal : aligned (asmSem.align t1) (asmSem.regs t1 r1) = true).
{ rewrite Hreg, (sr_t1_align R0). exact (state_rel_aligned_pos _ _ _ _ _ _ _ x R Henc). }
assert (Hft : ~ asmSem.failed t1').
{ unfold t1'. ast_cbn. rewrite Hal, (failed_false _ (sr_t1_failed R0)). cbn. discriminate. }
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (JumpReg r1) Et)
as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split.
{ apply (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _))). }
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hasm_ok]. }
fold cfg t1' in Hl.

exists l,t1',ms2. split; [exact bound|]. split; [intros k; exact (proj1 (Hl k))|].
split.
- apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
- apply state_rel_shift_interfer. unfold upd_pc.
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 x R).
+ exact (proj1 (proj2 (proj2 (Hl 0)))).
+ unfold t1'. ast_cbn. exact Hreg.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ exact Hft.
Qed.







End LabPrice.
End LabPrice.

Module Qz20e.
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
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.


Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump.

Import ReducedTypes Configuration ReducedEncoderCases.
Import LabPrice Qz20b Qz20c.
Section ControlPrices.
Context {Ffi : Type}.
Theorem price_Jump p code2 labs (s1 : labSem.state 64 config Ffi) l1 l2 w bytes n x :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (Jump (Lab l1 l2)) w bytes n) ->
loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (upd_pc x (dec_clock s1)).
Proof.
intros Hc Hf Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_Jump mc_conf s1 t1 code2 labs ffis p (Lab l1 l2) w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
pose proof (sr_loc_to_pc R0 _ _ _ Hx) as Hll.
pose proof (lab_lookup_IMP _ _ _ _ Hll) as Hfp.
rewrite Hfp in Htt.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok get_label] in Hjok. rewrite Hll in Hjok. cbv zeta in Hjok.
destruct Hjok as (He2 & _ & _). cbn [lab_inst] in He2. rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (t1' := asm (asm.Jump tt) (asmSem.pc t1 + n2w (LENGTH (encode cfg (asm.Jump tt))))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (asm.Jump tt) Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
fold cfg t1' in Hl.
exists l,t1',ms2. split.
- unfold layout_price. cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout.
assert (length_enc : LENGTH (encode cfg (asm.Jump tt)) = 4 * LENGTH (riscv_target.riscv_ast (asm.Jump tt))).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. }
fold cfg in layout. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. unfold upd_pc.
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 x R).
* exact (proj1 (proj2 (proj2 (Hl 0)))).
* unfold t1'. ast_cbn. rewrite (sr_pc R0), Htt. word_ring.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* exact Hft.
Qed.

Theorem price_JumpCmp_true p code2 labs (s1 : labSem.state 64 config Ffi) cmp rr ri l1 l2 w bytes n x :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri (Lab l1 l2)) w bytes n) ->
wordSem.word_cmp cmp (read_reg rr s1) (labSem.reg_imm ri s1) = SOME true ->
loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (upd_pc x (dec_clock s1)).
Proof.
intros Hc Hf Hcmp Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
pose proof (word_cmp_lemma mc_conf code2 labs p s1 t1 ms1 cmp rr ri true (conj R Hcmp)) as Hcmp'.
destruct (IMP_bytes_in_memory_JumpCmp mc_conf s1 t1 code2 labs ffis p cmp rr ri (Lab l1 l2) w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
pose proof (sr_loc_to_pc R0 _ _ _ Hx) as Hll.
pose proof (lab_lookup_IMP _ _ _ _ Hll) as Hfp.
rewrite Hfp in Htt.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok get_label] in Hjok. rewrite Hll in Hjok. cbv zeta in Hjok.
destruct Hjok as (He2 & _ & _). cbn [lab_inst] in He2. rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (i := asm.JumpCmp cmp rr ri tt).
set (t1' := asm i (asmSem.pc t1 + n2w (LENGTH (encode cfg i)))%w t1).
assert (Ht1' : t1' = asmSem.upd_pc (asmSem.pc t1 + tt)%w t1).
{ unfold t1', i. cbn [asm]. rewrite <- Hcmp'. reflexivity. }
assert (Hft : ~ asmSem.failed t1') by (rewrite Ht1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) i Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
fold cfg t1' in Hl.
exists l,t1',ms2. split.
- unfold layout_price. cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout.
assert (length_enc : LENGTH (encode cfg i) = 4 * LENGTH (riscv_target.riscv_ast i)).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. }
fold cfg in layout. fold i in layout. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. unfold upd_pc.
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 x R);
[exact (proj1 (proj2 (proj2 (Hl 0))))|..|exact Hft]; rewrite Ht1'; ast_cbn; try reflexivity.
rewrite (sr_pc R0), Htt. word_ring.
Qed.

Theorem price_JumpCmp_false p code2 labs (s1 : labSem.state 64 config Ffi) cmp rr ri jt w bytes n :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jt) w bytes n) ->
wordSem.word_cmp cmp (read_reg rr s1) (labSem.reg_imm ri s1) = SOME false ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock s1)).
Proof.
intros Hc Hf Hcmp mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
pose proof (word_cmp_lemma mc_conf code2 labs p s1 t1 ms1 cmp rr ri false (conj R Hcmp)) as Hcmp'.
destruct (IMP_bytes_in_memory_JumpCmp_1 mc_conf s1 t1 code2 labs ffis p cmp rr ri jt w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & bytes' & Htt & He & Hbm & Hpv & Hok).
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & _ & _ & _ & _ & Hpv' & Hdis).
{ intros op re a0 bs l E. discriminate E. }
assert (Hlen : LENGTH (line_bytes j) = LENGTH bytes') by lia.
rewrite Hlen in Hdis.
set (i := asm.JumpCmp cmp rr ri tt).
set (t1' := asm i (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
assert (Ht1' : t1' = asmSem.upd_pc (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
{ unfold t1', i. cbn [asm]. rewrite <- Hcmp'. reflexivity. }
assert (Hft : ~ asmSem.failed t1') by (rewrite Ht1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) i t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split; [rewrite Ht1'; ast_cbn; rewrite (sr_pc R0); exact Hbm|].
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros y E; discriminate E. }
exists l,t1',ms2. split.
- unfold layout_price. rewrite Hpv. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. unfold inc_pc.
change (pc (dec_clock s1) + 1) with (pc s1 + 1).
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 (pc s1 + 1) R);
[exact (proj1 (proj2 (proj2 (Hl 0))))|..|exact Hft]; rewrite Ht1'; ast_cbn; try reflexivity.
rewrite (sr_pc R0), Hpv, <- WORD_ADD_ASSOC, word_add_n2w. reflexivity.
Qed.

Theorem price_LocValue p code2 labs (s1 : labSem.state 64 config Ffi) r l1 l2 w bytes n x :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (LocValue r (Lab l1 l2)) w bytes n) ->
loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock (upd_reg r (Loc l1 l2) s1))).
Proof.
intros Hc Hf Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_LocValue mc_conf s1 t1 code2 labs ffis p r l1 l2 w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & bytes' & Htt & He & Hbm & Hpv & Hok).
pose proof (sr_loc_to_pc R0 _ _ _ Hx) as Hll.
pose proof (lab_lookup_IMP _ _ _ _ Hll) as Hfp.
rewrite Hfp in Htt.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & _ & _ & _ & _ & Hpv' & Hdis).
{ intros op re a0 bs l E. discriminate E. }
assert (Hlen : LENGTH (line_bytes j) = LENGTH bytes') by lia.
rewrite Hlen in Hdis.
set (i := asm.Loc r tt).
set (t1' := asm i (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1', i; ast_cbn; exact (sr_t1_failed R0)).
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) i t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split; [unfold t1', i; ast_cbn; rewrite (sr_pc R0); exact Hbm|].
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros y E; discriminate E. }
exists l,t1',ms2. split.
- unfold layout_price. rewrite Hpv. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer.
apply (state_rel_inst_step mc_conf code2 labs p s1 _ t1 t1' ms1 ms2 R
(proj1 (proj2 (proj2 (Hl 0)))));
unfold t1', i; lst_cbn; ast_cbn; try reflexivity.
* exact (sr_s1_failed R0).
* exact Hft.
* rewrite (sr_pc R0), Hpv, <- WORD_ADD_ASSOC, word_add_n2w. reflexivity.
* exact (sr_fp_regs R0).
* intros r'. rewrite !APPLY_UPDATE_THM. destruct (decide (r = r')) as [<-|].
-- cbn [word_loc_val]. rewrite Hll, (sr_pc R0), Htt. f_equal. word_ring.
-- exact (sr_regs R0 r').
* intros a0 Ha. exact (proj2 (proj2 (sr_mem R0 a0 Ha))).
Qed.


Definition lab_finish budget p code2 labs (s : labSem.state 64 config Ffi) res io :=
forall (mc : machine_config 64 riscv_state RiscVProjection) a ms,
target mc = riscvTarget -> oracle_tie mc ms s ->
state_rel (mc,(code2,(labs,p))) s a ms ->
exists cost ms', cost <= budget /\ targetSem.evaluate mc (ffi s) cost ms = (res,(ms',io)).

Lemma finish_after_edge u v p code2 labs s t res io :
lab_edge u p code2 labs s t -> lab_finish v p code2 labs t res io ->
lab_finish (u+v) p code2 labs s res io.
Proof.
intros edge final mc a ms Et Ho R.
destruct (edge _ _ _ Et Ho R) as [l [a1 [ms1 [B [step [Ho1 R1]]]]]].
destruct (final (shift_interfer l mc) a1 ms1 Et Ho1 R1) as [k [ms' [C E]]].
exists (k+l),ms'; split; [lia|rewrite step; exact E].
Qed.

Theorem halt_price p code2 labs (s1 : labSem.state 64 config Ffi) w bytes n w0 :
asm_fetch s1 = SOME (LabAsm labLang.Halt w bytes n) ->
regs s1 (ptr_reg s1) = wordLang.Word w0 ->
lab_finish (1 + layout_price code2 (pc s1)) p code2 labs s1
(if bool_decide (w0 = n2w 0) then Halt Success else Halt Resource_limit_hit) (ffi s1).
Proof.
intros Hf Ep mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
assert (Ew0 : asmSem.regs t1 (ptr_reg s1) = w0).
{ pose proof (sr_regs R0 (ptr_reg s1)) as E. rewrite Ep in E. cbn [word_loc_val] in E.
injection E as E. auto. }
destruct (IMP_bytes_in_memory_Halt mc_conf s1 t1 code2 labs ffis p w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok] in Hjok. cbv zeta in Hjok. destruct Hjok as (He2 & _ & _).
rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (t1' := asm (asm.Jump tt) (asmSem.pc t1 + n2w (LENGTH (encode cfg (asm.Jump tt))))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (asm.Jump tt) Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
fold cfg t1' in Hl.
destruct (Hl 1) as (E1 & _ & Htsr & _).
pose proof Htsr as (_ & Hpc & _).
assert (Hpc' : get_pc mc_conf.(target) ms2 = mc_conf.(halt_pc)).
{ rewrite Hpc. unfold t1'. ast_cbn. rewrite (sr_pc R0), Htt, <- (sr_halt_pos R0), <- word_add_n2w.
word_ring. }
exists (1+l),ms2. split.
{ unfold layout_price. apply N.add_le_mono_l. apply N.div_le_lower_bound; [lia|].
cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout. fold cfg in layout.
assert (length_enc : LENGTH (encode cfg (asm.Jump tt)) = 4*LENGTH (riscv_target.riscv_ast (asm.Jump tt))).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. } lia. }
rewrite E1, targetSem.evaluate_eqn.
change (1 =? 0) with false; cbv iota. unfold targetSem.evaluate_body.
change (target (shift_interfer l mc_conf)) with (target mc_conf).
change (prog_addresses (shift_interfer l mc_conf)) with (prog_addresses mc_conf).
change (halt_pc (shift_interfer l mc_conf)) with (halt_pc mc_conf).
change (targetSem.ptr_reg (shift_interfer l mc_conf)) with (targetSem.ptr_reg mc_conf).
destruct (classical_dec _) as [Hin|_].
{ exfalso. rewrite Hpc' in Hin. apply (sr_halt_pc R0). exact (proj1 Hin). }
rewrite Hpc'. destruct (decide (halt_pc mc_conf = halt_pc mc_conf)) as [_|]; [|congruence].
rewrite (sr_ptr_reg R0), (reg_ok_tsr mc_conf t1' ms2 _ Htsr (sr_ptr_reg_ok R0)).
unfold t1'. ast_cbn. rewrite Ew0.
destruct (decide (w0 = n2w 0)) as [E|E].
- rewrite (proj2 (bool_decide_spec _) E). reflexivity.
- rewrite (bool_decide_false _ E). reflexivity.
Qed.
End ControlPrices.
End Qz20e.

Module Qz20f.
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
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.


Ltac mc_cbn :=
cbn [set_ffi_interfer set_next_interfer set_ccache_interfer shift_interfer
target prog_addresses shared_addresses ffi_entry_pcs ffi_names targetSem.ptr_reg
targetSem.len_reg targetSem.ptr2_reg targetSem.len2_reg ffi_interfer callee_saved_regs
next_interfer halt_pc ccache_pc ccache_interfer mmio_info] in *.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi.

Import Configuration ReducedEncoderCases.
Import LabPrice Qz20e Qz20b.
Section External.
Context {Ffi : Type}.
Theorem external_price p code2 labs tail res io (s1 : labSem.state 64 config Ffi) name w bytes n wl wp wl2 wp2 n1 n2 xb xb2 new_pc :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (CallFFI name) w bytes n) ->
regs s1 (len_reg s1) = Word wl -> regs s1 (ptr_reg s1) = Word wp ->
regs s1 (len2_reg s1) = Word wl2 -> regs s1 (ptr2_reg s1) = Word wp2 ->
regs s1 (link_reg s1) = Loc n1 n2 ->
read_bytearray wp (w2n wl) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)) = SOME xb ->
read_bytearray wp2 (w2n wl2) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)) = SOME xb2 ->
loc_to_pc n1 n2 (code s1) = SOME new_pc ->
(match call_FFI (ffi s1) (ExtCall name) xb xb2 with
| FFI_final outcome => res = Halt (FFI_outcome outcome) /\ io = ffi s1
| FFI_return new_ffi new_bytes =>
let new_io_regs := shift_seq 1 (io_regs s1) in
let new_io_fp_regs := shift_seq 1 (io_fp_regs s1) in
let new_m := write_bytearray wp2 new_bytes (mem s1) (mem_domain s1) (be s1) in
lab_finish tail p code2 labs (mk_state
(fun a0 => get_reg_value (io_regs s1 0 (ExtCall name) a0) (regs s1 a0) Word)
(fun n => io_fp_regs s1 0 n)
new_m (mem_domain s1) (shared_mem_domain s1) new_pc (be s1) new_ffi
new_io_regs (cc_regs s1) new_io_fp_regs (cc_fp_regs s1) (code s1)
(compile s1) (compile_oracle s1) (code_buffer s1) (clock s1 - 1) (failed s1)
(ptr_reg s1) (len_reg s1) (ptr2_reg s1) (len2_reg s1) (link_reg s1))
res io
end) ->
lab_finish (layout_price code2 (pc s1) + 1 + tail) p code2 labs s1 res io.
Proof.
intros Hc Hf Hl1 Hp1 Hl2 Hp2 Hlink Hxb Hxb2 Hnp continuation mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
(* registers of the source state in the target state *)
assert (Hreg : forall r w0, regs s1 r = Word w0 -> asmSem.regs t1 r = w0).
{ intros r w0 E. pose proof (sr_regs R0 r) as E'. rewrite E in E'. cbn [word_loc_val] in E'.
injection E' as E'. auto. }
assert (Hlinkv : asmSem.regs t1 (link_reg s1) = (p + n2w (pos_val new_pc 0 code2))%w).
{ pose proof (sr_regs R0 (link_reg s1)) as E. rewrite Hlink in E. cbn [word_loc_val] in E.
rewrite (sr_loc_to_pc R0 _ _ _ Hnp) in E. injection E as E. auto. }
(* the jump to the FFI entry point *)
destruct (IMP_bytes_in_memory_CallFFI mc_conf s1 t1 code2 labs ffis p name w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok] in Hjok. cbv zeta in Hjok. destruct Hjok as (He2 & _ & _).
fold ffis in He2. rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (t1' := asm (asm.Jump tt) (asmSem.pc t1 + n2w (LENGTH (encode cfg (asm.Jump tt))))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (asm.Jump tt) Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
assert (charge : l <= layout_price code2 (pc s1)).
{ unfold layout_price. apply N.div_le_lower_bound; [lia|].
cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout. fold cfg in layout.
assert (length_enc : LENGTH (encode cfg (asm.Jump tt)) = 4*LENGTH (riscv_target.riscv_ast (asm.Jump tt))).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. } lia. }
fold cfg t1' in Hl.
pose proof (proj1 (proj2 (proj2 (Hl 0)))) as Htsr.
pose proof (proj2 (proj2 (proj2 (Hl 0)))) as Hl0.
(* the FFI index *)
assert (Hmem : is_true (MEM (ExtCall name) mc_conf.(ffi_names))).
{ destruct (has_io_name_find_index (code s1) name (IMP_has_io_name s1 name w bytes n Hf)) as [y Hy].
assert (Hm : is_true (MEM (ExtCall name) (find_ffi_names (code s1)))).
{ destruct (MEM (ExtCall name) (find_ffi_names (code s1))) eqn:E; [reflexivity|].
exfalso. pose proof (proj1 (find_index_NOT_MEM (find_ffi_names (code s1)) (ExtCall name) 0)) as Hn.
rewrite Hn in Hy; [discriminate|rewrite E; discriminate]. }
pose proof (sr_ffi_names_subset R0) as Hsub. unfold list_subset, is_true in Hsub.
rewrite EVERY_Forall, List.Forall_forall in Hsub. apply Hsub.
apply filter_In. split; [apply MEM_In, Hm|]. apply bool_decide_spec. eauto. }
destruct (sr_mmio R0) as (i & Hi & Hmm).
assert (Hlt : get_ffi_index mc_conf.(ffi_names) (ExtCall name) < i)
by (apply (ffi_name_NOT_Mapped _ i (ExtCall name)); split; [exact Hi|split; [eauto|exact Hmem]]).
set (idx := get_ffi_index mc_conf.(ffi_names) (ExtCall name)) in *.
assert (Hidx : get_ffi_index ffis (ExtCall name) = idx).
{ clear -Hmem Hlt Hi. unfold ffis, idx, get_ffi_index in *. rewrite Hi. cbn [THE].
destruct (find_index_MEM mc_conf.(ffi_names) (ExtCall name) 0 Hmem) as (j & Hj & _ & _).
rewrite Hj in Hlt |- *. cbn [the] in Hlt |- *.
rewrite (find_index_TAKE _ _ _ _ Hj Hlt). reflexivity. }
rewrite Hidx in Htt.
destruct (sr_ffi_pos R0 (ExtCall name) i (conj Hmem (conj Hi Hlt))) as (_ & Hnotin & Hnh & Hnc & Hfind).
fold idx in Hnotin, Hnh, Hnc, Hfind.
assert (Hpc2 : get_pc mc_conf.(target) ms2 = (p - n2w ((3 + idx) * ffi_offset))%w).
{ pose proof Htsr as (_ & E & _). rewrite E. unfold t1'. ast_cbn.
rewrite (sr_pc R0), Htt, <- word_add_n2w. word_ring. }
assert (HEL : EL idx mc_conf.(ffi_names) = ExtCall name) by exact (EL_get_ffi_index_MEM _ _ Hmem).
assert (HAL : ALOOKUP mc_conf.(mmio_info) idx = NONE).
{ specialize (Hmm idx). destruct (decide (i <= idx < LENGTH mc_conf.(ffi_names))) as [[H1 _]|]; [lia|exact Hmm]. }
assert (Hbytes : forall ad, ad IN mc_conf.(prog_addresses) ->
get_byte mc_conf.(target) ms2 ad = asmSem.mem t1 ad).
{ intros ad Had. pose proof Htsr as (_ & _ & E & _). rewrite (sr_prog_addresses R0) in Had.
unfold t1' in E. ast_cbn. apply E. exact Had. }
assert (Hgr : forall r, reg_ok r cfg -> get_reg mc_conf.(target) ms2 r = asmSem.regs t1 r).
{ intros r Hr. rewrite (reg_ok_tsr mc_conf t1' ms2 r Htsr Hr). unfold t1'. ast_cbn. reflexivity. }
assert (Hread : read_ffi_bytearrays mc_conf ms2 = (SOME xb, SOME xb2)).
{ unfold read_ffi_bytearrays, read_ffi_bytearray.
rewrite (sr_ptr_reg R0), (sr_len_reg R0), (sr_ptr2_reg R0), (sr_len2_reg R0).
rewrite !Hgr by first [exact (sr_ptr_reg_ok R0)|exact (sr_len_reg_ok R0)|
exact (sr_ptr2_reg_ok R0)|exact (sr_len2_reg_ok R0)].
rewrite (Hreg _ _ Hl1), (Hreg _ _ Hp1), (Hreg _ _ Hl2), (Hreg _ _ Hp2).
assert (Ef : (fun ad => if classical_dec (ad IN mc_conf.(prog_addresses))
then SOME (get_byte mc_conf.(target) ms2 ad) else NONE) =
(fun ad => if classical_dec (ad IN mc_conf.(prog_addresses))
then SOME (asmSem.mem t1 ad) else NONE)).
{ apply functional_extensionality. intros ad. destruct (classical_dec _) as [Had|]; [|reflexivity].
rewrite Hbytes by exact Had. reflexivity. }
rewrite Ef.
rewrite (read_bytearray_state_rel mc_conf code2 labs p s1 t1 ms1 _ _ _ (conj R Hxb)).
rewrite (read_bytearray_state_rel mc_conf code2 labs p s1 t1 ms1 _ _ _ (conj R Hxb2)).
reflexivity. }
rewrite <- Hpc2 in Hnotin, Hnh, Hnc, Hfind.
assert (Hstep : forall K, K <> 0 ->
targetSem.evaluate (shift_interfer l mc_conf) (ffi s1) K ms2 =
match call_FFI (ffi s1) (ExtCall name) xb xb2 with
| FFI_final outcome => (Halt (FFI_outcome outcome), (ms2, ffi s1))
| FFI_return new_ffi new_bytes =>
targetSem.evaluate (set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) (shift_interfer l mc_conf))
new_ffi (K - 1) (mc_conf.(ffi_interfer) 0 (idx, (new_bytes, ms2)))
end).
{ intros K HK. exact (evaluate_ExtCall_step (shift_interfer l mc_conf) (ffi s1) K ms2 idx name xb xb2
HK Hnotin Hnh Hnc Hfind HEL HAL Hread). }
destruct (call_FFI (ffi s1) (ExtCall name) xb xb2) as [new_ffi new_bytes|outcome] eqn:Ecall.
- (* FFI_return *)
cbv zeta in continuation.
set (t1'' := asmSem.set_pc (p + n2w (pos_val new_pc 0 code2))%w
(asmSem.set_mem (asm_write_bytearray wp2 new_bytes (asmSem.mem t1))
(asmSem.set_fp_regs (fun n => io_fp_regs s1 0 n)
(asmSem.set_regs (fun a0 => get_reg_value (io_regs s1 0 (ExtCall name) a0)
(asmSem.regs t1 a0) I) t1)))).
set (ms3 := mc_conf.(ffi_interfer) 0 (idx, (new_bytes, ms2))).
assert (Hfn : forall k, find_next_interference mc_conf (ffi s1) (k + l) ms1 =
find_next_interference (shift_interfer l mc_conf) (ffi s1) k ms2)
by (intros k; exact (proj1 (proj2 (Hl k)))).
assert (HnotinD : get_pc mc_conf.(target) ms2 NOTIN mc_conf.(prog_addresses) DIFF set mc_conf.(ffi_entry_pcs))
by (intros [H1 _]; exact (Hnotin H1)).
destruct (oracle_tie_ExtCall_residues mc_conf ms1 s1 ms2 l idx name xb xb2 new_ffi new_bytes t1
(conj Ho (conj Hfn (conj HnotinD (conj Hnh (conj Hnc (conj Hfind (conj HEL
(conj HAL (conj Hread Ecall)))))))))) as [Eregs Efp].
assert (Htsr3 : target_state_rel mc_conf.(target) t1'' ms3).
{ assert (Hal : aligned (code_alignment cfg) (asmSem.regs t1 (link_reg s1)) = true).
{ rewrite Hlinkv. exact (state_rel_aligned_pos _ _ _ _ _ _ _ new_pc R Henc). }
assert (Ht1'eq : asmSem.set_pc (p - n2w ((3 + idx) * ffi_offset))%w t1 = t1').
{ unfold t1'. cbn [asm]. unfold asmSem.jump_to_offset, asmSem.upd_pc. f_equal.
rewrite (sr_pc R0), Htt, <- word_add_n2w. word_ring. }
assert (Ecall' : call_FFI (ffi s1) (EL idx mc_conf.(ffi_names)) xb xb2 = FFI_return new_ffi new_bytes)
by (rewrite HEL; exact Ecall).
assert (Htsr' : target_state_rel mc_conf.(target)
(asmSem.set_pc (p - n2w ((3 + idx) * ffi_offset))%w t1) ms2)
by (rewrite Ht1'eq; exact Htsr).
pose proof (sr_ffi R0 ms2 0 idx new_bytes t1 xb xb2 (ffi s1) new_ffi i
(conj Hi (conj Hlt (conj Hread (conj (RTC_REFL _ _) (conj Ecall'
(conj (sr_prog_addresses R0) (conj Htsr' Hal)))))))) as X.
cbv zeta in X.
rewrite <- Eregs, <- Efp, Hlinkv, (Hreg _ _ Hp2) in X. exact X. }
specialize (continuation (set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) (shift_interfer l mc_conf))
t1'' ms3 Et).
destruct continuation as [k [ms' [B E]]].
{ apply (oracle_tie_ffi_next (shift_interfer l mc_conf) ms2 s1 idx new_bytes ms2 ms3
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) (shift_interfer l mc_conf)) new_ffi).
split; [exact (oracle_tie_shift_interfer mc_conf ms1 s1 l ms2 (conj Ho Hfn))|].
split.
{ apply (next_interference_ExtCall (shift_interfer l mc_conf) ms2 idx name xb xb2 (ffi s1) new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact Hnh|]. split; [exact Hnc|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|]. split; [exact Hread|exact Ecall]. }
repeat split. }
{
apply (state_rel_CallFFI mc_conf code2 labs p s1 t1 ms1 ms3 l name wp2 wl2 n1 n2 new_pc xb2 new_ffi
new_bytes R Hp2 Hl2 Hlink Hnp Hxb2).
- exists (ExtCall name), xb, xb2, new_bytes. exact Ecall.
- pose proof (call_FFI_LENGTH _ _ _ _ _ _ Ecall) as E1.
pose proof (read_bytearray_LENGTH _ _ _ _ Hxb2) as E2. lia.
- exact Htsr3. }

exists ((k+1)+l),ms'. split; [lia|]. rewrite (proj1 (Hl (k+1))),Hstep by lia.
replace (k+1-1) with k by lia. exact E.
- destruct continuation as [-> ->]. exists (1+l),ms2. split; [lia|].
rewrite (proj1 (Hl 1)),Hstep by lia. reflexivity.
Qed.
End External.
End Qz20f.

Module Qz210.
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
Import Qz20e.
Section SharedPrice.
Context {Ffi : Type}.
Theorem shared_price p code2 labs tail res s2 (s1 : labSem.state 64 config Ffi) m r ad bytes len :
clock s1 <> 0 ->
asm_fetch s1 = SOME (Asm (ShareMem m r ad) bytes len) ->
(forall s', clock s' < clock s1 -> code s' = code s1 -> labSem.evaluate s' = (res,s2) ->
lab_finish tail p code2 labs s' res (ffi s2)) ->
(match share_mem_op m r ad s1 with
| SOME (FFI_final outcome, s') => (Halt (FFI_outcome outcome), s')
| SOME (FFI_return _ _, s') =>
labSem.evaluate (set_io_fp_regs (shift_seq 1 (io_fp_regs s'))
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

End SharedPrice.
End Qz210.

Module Qz211.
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
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm.
Import ReducedTypes Configuration ReducedEncoderCases.
Import LabPrice Qz20b Qz20c.
Import wordLang (Word).

Section BufferPrice.
Context {Ffi : Type}.
Theorem buffer_price p code2 labs (s1 : labSem.state 64 config Ffi) r1 r2 bytes len w1 w2 new_cb :
clock s1 <> 0 ->
asm_fetch s1 = SOME (Asm (Cbw r1 r2) bytes len) ->
read_reg r1 s1 = Word w1 -> read_reg r2 s1 = Word w2 ->
wordSem.buffer_write (code_buffer s1) w1 (w2w w2) = SOME new_cb ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock (set_code_buffer new_cb s1))).
Proof.
intros Hc Hf Hr1 Hr2 Hbw mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
assert (Et1 : asmSem.regs t1 r1 = w1).
{ pose proof (sr_regs R0 r1) as E. rewrite Hr1 in E. cbn [word_loc_val] in E. injection E as E. auto. }
assert (Et2 : asmSem.regs t1 r2 = w2).
{ pose proof (sr_regs R0 r2) as E. rewrite Hr2 in E. cbn [word_loc_val] in E. injection E as E. auto. }
set (cb := code_buffer s1) in *.
unfold wordSem.buffer_write in Hbw.
destruct (bool_decide _ && _) eqn:Ebw; [|discriminate]. injection Hbw as <-.
apply Bool.andb_true_iff in Ebw as [Ew1 Hsp]. apply bool_decide_spec in Ew1. apply N.ltb_lt in Hsp.
assert (Hw1 : w1 = (position cb + n2w (LENGTH (buffer_buffer cb) + 0))%w).
{ rewrite <- Ew1, N.add_0_r. replace (dimindex 8 DIV 8) with 1 by reflexivity. word_ring. }
destruct (sr_cb_space R0 0 Hsp) as [Hw1d Hw1s]. fold cb in Hw1d, Hw1s. rewrite <- Hw1 in Hw1d, Hw1s.
destruct (store8_fields t1 r1 r2 ltac:(rewrite Et1; exact Hw1d))
as (Fm & Fr & Ffp & Ff & Fdm & Fbe & Fal & Flr).
rewrite Et1, Et2 in Fm.
destruct (IMP_bytes_in_memory_Cbw mc_conf s1 t1 code2 labs ffis p r1 r2 bytes len
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (bytes' & He & Hbm & Hbm' & Hpv & Hok).
set (jj := Mem Store8 r2 (Addr r1 (n2w 0) : asm.addr 64)) in *.
set (t1' := asm (Inst jj) (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
pose proof (pos_val_bound (pc s1 + 1) 0 code2 cfg labs ffis 0 (sr_all_enc_ok R0)) as Hpb.
pose proof (sr_cb_bound R0) as Hcbb. fold cb in Hcbb.
pose proof (sr_cb_position R0) as Hcbp. fold cb in Hcbp.
assert (Hw1p : w1 = (p + n2w (LENGTH (prog_to_bytes code2) + LENGTH (buffer_buffer cb)))%w).
{ rewrite Hw1, Hcbp, N.add_0_r, <- word_add_n2w. word_ring. }
assert (Hne : forall n, n < LENGTH bytes' -> (asmSem.pc t1 + n2w n)%w <> w1).
{ intros n Hn E. rewrite (sr_pc R0), Hw1p, <- WORD_ADD_ASSOC, word_add_n2w in E.
apply add_n2w_inj in E; lia. }
assert (Hfail' : ~ asmSem.failed t1').
{ unfold t1'. ast_cbn. rewrite Ff. exact (sr_t1_failed R0). }
assert (Hdis : ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes')).
{ apply (IMP_ffi_entry_pcs_disjoint_Asm s1 mc_conf code2 labs ffis (Cbw r1 r2) bytes len p).
split; [exact (sr_code_similar R0)|]. split; [exact (sr_all_enc_ok R0)|].
split; [exact (asm_fetch_aux_of _ _ Hf)|]. split; [intros op re a0 E; discriminate E|].
split; [exact (sr_share_mem_domain_code_rel R0)|]. split; [exact Hbm'|].
split; [rewrite Hpv; apply N.add_comm|exact (sr_pc R0)]. }
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) (Inst jj) t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split.
{ rewrite (sr_pc R0). apply (bytes_in_memory_change_mem _ _ (asmSem.mem t1)). split; [exact Hbm|].
intros n Hn. unfold t1'. ast_cbn. rewrite Fm, APPLY_UPDATE_THM.
destruct (decide (w1 = (p + n2w (pos_val (pc s1) 0 code2) + n2w n)%w)) as [E|]; [|reflexivity].
exfalso. apply (Hne n Hn). rewrite (sr_pc R0). symmetry. exact E. }
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hfail'|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros x E; discriminate E. }
exists l,t1',ms2. split.
- unfold layout_price; rewrite Hpv. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. apply state_rel_iff.
pose proof (proj1 (proj2 (proj2 (Hl 0)))) as Htsr.
pose proof (sr_mem R0) as Smem. pose proof (sr_cb_space R0) as Scbs.
pose proof (sr_cb_ffi_entry R0) as Sffe. pose proof (sr_pc R0) as Spc.
destruct R0. constructor; lst_cbn; unfold t1'; ast_cbn;
rewrite ?Fr, ?Ffp, ?Fdm, ?Fbe, ?Fal, ?Flr; try assumption.
all: cbn [position buffer_buffer space_left wordSem.position wordSem.buffer_buffer wordSem.space_left].
* intros a0 Ha. destruct (Smem a0 Ha) as (H1 & H2 & H3).
split; [exact H1|split; [exact H2|]]. rewrite Fm, APPLY_UPDATE_THM.
destruct (decide (w1 = a0)) as [<-|]; [exfalso; exact (Hw1s H2)|exact H3].
* intros n Hn. cbv zeta in Scbs. rewrite LENGTH_app. change (LENGTH [w2w w2 : word8]) with 1.
replace (LENGTH (buffer_buffer cb) + 1 + n) with (LENGTH (buffer_buffer cb) + (n + 1)) by lia.
apply Scbs. cbn [wordSem.space_left] in Hn. unfold cb in *. lia.
* assert (Fm' : asmSem.mem (inst jj t1) = (w1 =+ w2w w2) (asmSem.mem t1))
by (apply functional_extensionality; exact Fm).
rewrite Fm'. apply bytes_in_mem_UPDATE. split; [|assumption].
intros n Hn E. rewrite Hw1p in E. apply add_n2w_inj in E; lia.
* assert (Fm' : asmSem.mem (inst jj t1) = (w1 =+ w2w w2) (asmSem.mem t1))
by (apply functional_extensionality; exact Fm).
rewrite Fm'. apply bytes_in_mem_APPEND. split.
-- apply bytes_in_mem_UPDATE. split; [|assumption].
intros n Hn E. rewrite Hw1 in E. apply add_n2w_inj in E; lia.
-- cbn [bytes_in_mem]. rewrite <- (N.add_0_r (LENGTH (buffer_buffer cb))), <- Hw1.
split; [exact Hw1d|]. split; [exact Hw1s|]. split; [|exact Logic.I].
rewrite APPLY_UPDATE_THM. destruct (decide (w1 = w1)); [reflexivity|congruence].
* rewrite LENGTH_app. change (LENGTH [w2w w2 : word8]) with 1. lia.
* intros bn Hbn. apply Sffe. cbn [wordSem.space_left wordSem.buffer_buffer] in Hbn. unfold cb in *. rewrite LENGTH_app in Hbn. change (LENGTH [w2w w2 : word8]) with 1 in Hbn. lia.
* rewrite Spc, Hpv, <- WORD_ADD_ASSOC, word_add_n2w. reflexivity.
Qed.

End BufferPrice.
End Qz211.

Module Qz212.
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
Import LabPrice Qz20e Qz20f Qz210 Qz211.
Section BoundedLab.
Context {Ffi : Type}.

Lemma finish_weaken k k' p code2 labs (s : labSem.state 64 config Ffi) res io :
k <= k' -> lab_finish k p code2 labs s res io -> lab_finish k' p code2 labs s res io.
Proof.
intros L H mc t ms Et Ho R. destruct (H mc t ms Et Ho R) as [n [ms2 [B E]]].
exists n,ms2; split; [lia|exact E].
Qed.

(** The installed guest is static. Each fetched line has a target layout
    price, with one extra dispatch available for halt or an external call. *)
Definition lab_limits (source target_code : labLang.prog 64) width :=
forall s : labSem.state 64 config Ffi, code s = source ->
forall line, asm_fetch s = Some line ->
1 + layout_price target_code (pc s) <= width /\
match line with LabAsm Install _ _ _ => False | _ => True end.

Ltac lab_error H R := injection H as <- _; exfalso; apply R; reflexivity.

Lemma lab_clock_nonincreasing (s : labSem.state 64 config Ffi) res t :
labSem.evaluate s = (res,t) -> clock t <= clock s.
Proof.
revert res t. induction s as [s IH] using evaluate_clock_ind. intros res t H.
rewrite labSem.evaluate_def in H.
repeat (match type of H with context [match ?x with _ => _ end] => let E := fresh in destruct x eqn:E end; cbn beta iota zeta in H).
all: try (injection H as _ <-; try match goal with
E : share_mem_op _ _ _ _ = SOME (FFI_final _, _) |- _ =>
apply share_mem_op_final in E; subst end; apply N.le_refl).
all: match type of H with labSem.evaluate ?u = _ =>
assert (D : clock u < clock s) by (repeat match goal with
| E : (clock _ =? 0) = false |- _ => apply N.eqb_neq in E
| E : share_mem_op _ _ _ _ = SOME (FFI_return _ _, _) |- _ => apply share_mem_op_clock in E end;
lst_cbn; rewrite ?asm_inst_clock; lia);
specialize (IH u D res t H); lia end.
Qed.

Theorem layout_spent_bound p target_code labs source width
(limits : lab_limits source target_code width) :
forall (s : labSem.state 64 config Ffi) res t,
code s = source -> labSem.evaluate s = (res,t) -> res <> Error ->
lab_finish (width*(N.min (clock s) (1+clock s-clock t))) p target_code labs s res (ffi t).
Proof.
intros s1. remember (clock s1) as n eqn:E. revert s1 E.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s1 E res t code_ok Hev Hres.
assert (recur : forall s', clock s' < clock s1 -> code s' = code s1 ->
labSem.evaluate s' = (res,t) ->
lab_finish (width*(N.min (clock s1-1) (clock s1-clock t))) p target_code labs s' res (ffi t)).
{ intros s' D C V. eapply finish_weaken; [|apply (IH (clock s') ltac:(lia) s' eq_refl res t
(eq_trans C code_ok) V Hres)]. apply N.mul_le_mono_l. pose proof (lab_clock_nonincreasing _ _ _ V). lia. }
clear IH. subst n.
pose proof (lab_clock_nonincreasing _ _ _ Hev) as leftover.
rewrite labSem.evaluate_def in Hev.
destruct (N.eqb_spec (clock s1) 0) as [Hc0|Hc].
{ injection Hev as <- <-. intros mc a ms Et Ho R. exists 0,ms. split; [lia|].
rewrite targetSem.evaluate_eqn; reflexivity. }
destruct (asm_fetch s1) as [line|] eqn:Hf; [|lab_error Hev Hres].
destruct (limits _ code_ok _ Hf) as [B static].
assert (budget : width + width*(N.min (clock s1-1) (clock s1-clock t)) = width*(N.min (clock s1) (1+clock s1-clock t))).
{ rewrite <- (N.mul_1_r width) at 1. rewrite <- N.mul_add_distr_l.
f_equal; lia. }
Ltac cost_edge rec H budget_eq edge :=
eapply finish_weaken; [|eapply finish_after_edge; [exact edge|eapply rec; [| |exact H]]];
[rewrite <- budget_eq; apply N.add_le_mono_r; lia|lst_cbn; lia|reflexivity].
destruct line as [k1 k2 l | b bytes len | x w bytes len].
- lab_error Hev Hres.
- destruct b as [i|r1 r2|m r ad].
+ destruct i as [i|w0|cmp0 rr ri w0|w0|r|r w0]; try (lab_error Hev Hres).
* cbv zeta in Hev. destruct (failed (asm_inst i s1)) eqn:Efl; [lab_error Hev Hres|].
destruct (asm_inst_consts i s1) as [_ [Ccode [Cclock _]]].
eapply finish_weaken; [|eapply finish_after_edge; [apply (inst_price _ _ _ _ _ _ _ Hc Hf ltac:(rewrite Efl; discriminate))|]].
-- rewrite <- budget; apply N.add_le_mono_r; lia.
-- eapply recur; [lst_cbn; rewrite Cclock; lia|lst_cbn; exact Ccode|exact Hev].
* destruct (regs s1 r) as [w1|n1 n2] eqn:Er; [lab_error Hev Hres|].
destruct (loc_to_pc n1 n2 (code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
cost_edge recur Hev budget (jumpreg_price p target_code labs _ _ _ _ _ _ _ Hf Er Ex).
+ destruct (regs s1 r1) as [w1|] eqn:Er1; [|lab_error Hev Hres].
destruct (regs s1 r2) as [w2|] eqn:Er2; [|lab_error Hev Hres].
destruct (wordSem.buffer_write (code_buffer s1) w1 (w2w w2)) as [cb|] eqn:Cb; [|lab_error Hev Hres].
cost_edge recur Hev budget (buffer_price p target_code labs _ _ _ _ _ _ _ _ Hc Hf Er1 Er2 Cb).
+ eapply finish_weaken; [|eapply (shared_price _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf recur Hev Hres)].
rewrite <- budget; apply N.add_le_mono_r; lia.
- destruct x as [[l1 l2]|cmp rr ri [l1 l2]|lab|r [l1 l2]|name| |].
+ cbn [get_pc_value] in Hev. destruct (loc_to_pc l1 l2 (code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
cost_edge recur Hev budget (price_Jump p target_code labs _ _ _ _ _ _ _ Hc Hf Ex).
+ destruct (wordSem.word_cmp cmp (regs s1 rr) (labSem.reg_imm ri s1)) as [[|]|] eqn:Ec; [| |lab_error Hev Hres].
* cbn [get_pc_value] in Hev. destruct (loc_to_pc l1 l2 (code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
cost_edge recur Hev budget (price_JumpCmp_true p target_code labs _ _ _ _ _ _ _ _ _ _ Hc Hf Ec Ex).
* cost_edge recur Hev budget (price_JumpCmp_false p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ec).
+ intros mc a ms Et Ho R. exfalso. exact (cc_Call _ _ _ _ _ Hf _ _ _ _ _ _ R).
+ cbn [get_pc_value lab_to_loc] in Hev. destruct (loc_to_pc l1 l2 (code s1)) as [x|] eqn:Ex.
* rewrite (bool_decide_false (SOME x = NONE)) in Hev by discriminate. cbv zeta in Hev.
cost_edge recur Hev budget (price_LocValue p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ex).
* rewrite (proj2 (bool_decide_spec (NONE = @NONE N)) eq_refl) in Hev. lab_error Hev Hres.
+ (* CallFFI *)
destruct (regs s1 (len_reg s1)) as [wl|] eqn:El1; [|lab_error Hev Hres].
destruct (regs s1 (ptr_reg s1)) as [wp|] eqn:Ep1; [|lab_error Hev Hres].
destruct (regs s1 (len2_reg s1)) as [wl2|] eqn:El2; [|lab_error Hev Hres].
destruct (regs s1 (ptr2_reg s1)) as [wp2|] eqn:Ep2; [|lab_error Hev Hres].
destruct (regs s1 (link_reg s1)) as [wlk|n1 n2] eqn:Elk; [lab_error Hev Hres|].
destruct (read_bytearray wp (w2n wl) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)))
as [xb|] eqn:Exb; [|lab_error Hev Hres].
destruct (read_bytearray wp2 (w2n wl2) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)))
as [xb2|] eqn:Exb2; [|lab_error Hev Hres].
destruct (loc_to_pc n1 n2 (code s1)) as [new_pc|] eqn:Enp; [|lab_error Hev Hres].

eapply finish_weaken; [|apply (external_price _ _ _ (width*(N.min (clock s1-1) (clock s1-clock t))) res (ffi t) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp)].
* rewrite <- budget. apply N.add_le_mono_r; lia.
* destruct (call_FFI (ffi s1) (ExtCall name) xb xb2) as [io bs|outcome].
-- eapply recur; [cbn [clock]; lia|reflexivity|exact Hev].
-- injection Hev as <- <-. auto.
+ contradiction.
+ destruct (regs s1 (ptr_reg s1)) as [v|] eqn:Ev; [|lab_error Hev Hres].
destruct (bool_decide (v = n2w 0)) eqn:zero; injection Hev as <- <-;
pose proof (halt_price p target_code labs s1 _ _ _ _ Hf Ev) as endprice;
rewrite zero in endprice; exact (finish_weaken (1 + layout_price target_code (pc s1)) (width*(N.min (clock s1) (1+clock s1-clock s1))) _ _ _ _ _ _ ltac:(rewrite <- budget; eapply N.le_trans; [exact B|apply N.le_add_r]) endprice).
Qed.



End BoundedLab.
End Qz212.

Module Qz213.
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
Import LabPrice Qz20e Qz20f Qz210 Qz211.
Import Qz212.

(** Traverse the layout backwards. The first component counts bytes before
    the first executable line. They are paid by the preceding fall-through
    instruction, even when the labels belong to the next section. *)
Definition extend_layout (line : labLang.line 64) (tail : N*N) :=
if is_Label line then (line_length line + fst tail, snd tail)
else (0, N.max (line_length line + fst tail) (snd tail)).
Definition layout_summary (code : labLang.prog 64) :=
fold_right (fun section tail => match section with Section_ _ lines =>
fold_right extend_layout tail lines end) (0,0) code.

Lemma layout_summary_sound code :
(forall base, pos_val 0 base code = base + fst (layout_summary code)) /\
(forall base i, pos_val (i+1) base code <= pos_val i base code + snd (layout_summary code)).
Proof.
induction code as [|[k lines] rest IH]; [change ((forall base : N, base = base+0) /\ (forall base i : N, base <= base+0)); split; intros; lia|].
induction lines as [|line lines IHlines]; [exact IH|].
destruct IHlines as [zero step].
change (layout_summary (Section_ k (line::lines)::rest)) with
(extend_layout line (layout_summary (Section_ k lines::rest))).
unfold extend_layout. destruct (is_Label line) eqn:L.
- split; intros; rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
+ rewrite zero; cbn [fst]; lia.
+ apply step.
- split.
+ intro base. rewrite (proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
change (base = base+0); lia.
+ intros base i. rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
rewrite (proj2 (N.eqb_neq (i+1) 0)) by lia.
replace (i+1-1) with i by lia. cbn [snd].
destruct (N.eqb_spec i 0) as [->|NZ].
* rewrite zero. pose proof (N.le_max_l (line_length line + fst (layout_summary (Section_ k lines::rest)))
(snd (layout_summary (Section_ k lines::rest)))). lia.
* specialize (step (base+line_length line) (i-1)).
replace (i-1+1) with i in step by lia.
eapply N.le_trans; [exact step|apply N.add_le_mono_l,N.le_max_r].
Qed.









Definition reflected_lab_width target_code := 1 + snd (layout_summary target_code)/4.
End Qz213.

Module Qz214.
(** Actual finite bootstrap trace with FFI guards at every executed edge. *)
Import Base.
Import NArith Lia.
Import words.
Import lemmas.
Import list.
Import list_to_set.
Import pred_set.
Import relation.
Import asm asmSem asmProps.

Import targetSem targetProps.
Import ffi.
Import Basic.
Import Parameters SubmissionModel BaselineArtifactLayout.
Import ReducedTypes Configuration.
Import Metadata Submission SubmissionFacts BootstrapMemory BootstrapProgram BootstrapPrefix BootstrapSteps BootstrapCopyLoop BootstrapCopyInvariant BootstrapCopyChecked BootstrapCodeFacts BootstrapTail BootstrapEvaluator BootstrapInitialRelation BootstrapComposition.
Open Scope N_scope.

Import BootstrapFfiTrace.
Import Qz20a Qz20b.
Local Opaque after copyState copyIteration.
Fixpoint native_cost (instructions : list (asm.asm 64)) : N :=
match instructions with
| [] => 0
| i::rest => LENGTH (riscv_target.riscv_ast i) + native_cost rest
end.

Section Trace.
Context {F} (io : ffi_state F).
Let mc := machineConfig baselineSubmission.
Definition priced_trace budget s t := forall ms,
prog_addresses mc = mem_domain s -> target_state_rel riscvTarget s ms ->
exists cost ms2, cost <= budget /\ ClockShift mc io cost ms ms2 /\
target_state_rel riscvTarget t ms2 /\ prog_addresses mc = mem_domain t.


Lemma trace_zero s : priced_trace 0 s s.
Proof.
intros ms D R. exists 0,ms. split; [lia|].
split; [apply clock_shift_reflexive|auto].
Qed.
Lemma trace_join p q s m t :
priced_trace p s m -> priced_trace q m t -> priced_trace (p+q) s t.
Proof.
intros first rest ms D R. destruct (first ms D R) as [a [m1 [A [S1 [R1 D1]]]]].
destruct (rest m1 D1 R1) as [b [m2 [B [S2 T]]]].
exists (b+a),m2. split; [lia|]. split; [eapply clock_shift_compose; eassumption|exact T].
Qed.
Lemma checked_cost instructions s :
Checked instructions s -> SafeCode instructions s ->
priced_trace (native_cost instructions) s (runCode instructions s).
Proof.
revert s; induction instructions as [|i rest IH]; intros s C S; [apply trace_zero|].
destruct C as [step C]. destruct S as [range S]. cbn [native_cost runCode].
eapply trace_join with (m:=after s i); [|exact (IH _ C S)].
intros ms D R. destruct (priced_evaluator io s ms i D (bootstrap_range_ffi _ _ range)
step R) as [cost [ms2 [bound [shift rel]]]].
exists cost,ms2; split; [exact bound|]. split; [exact shift|].
split; [exact rel|]. rewrite tail_after_mem_domain; exact D.
Qed.

Lemma copy_cost k : k <= 4606 ->
priced_trace (5*k) copyEntryAsm (copyState k).
Proof.
induction k using N.peano_ind; intro K.
- rewrite copy_state_zero. apply trace_zero.
- rewrite copy_state_successor,copy_iteration_run.
replace (5*N.succ k) with (5*k + native_cost copyLoopCode)
by (change (native_cost copyLoopCode) with 5; lia).
eapply trace_join; [apply IHk; lia|]. apply checked_cost.
+ apply copy_body_state_checked; lia.
+ apply copy_safe_code with (k:=k); [lia|apply copy_control_all; lia].
Qed.
Lemma bootstrap_cost : priced_trace bootstrapSteps initialAsm bootstrapEndpoint.
Proof.
change bootstrapSteps with (native_cost prefixCode + (5*4606 + native_cost tailCode)).
eapply trace_join with (m:=copyEntryAsm).
- rewrite <- prefix_endpoint; apply checked_cost; [exact prefix_checked|apply prefix_safe_code; reflexivity].
- eapply trace_join with (m:=copyState 4606); [apply copy_cost; lia|].
unfold bootstrapEndpoint. apply checked_cost.
+ apply tail_checked.
* exact (copy_pc 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_endian 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_domain 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_link 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_alignment 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_failed 4606 _ (copy_control_all 4606 ltac:(lia))).
* apply copy_control_code with (k:=4606); [lia|apply copy_bytes_all; lia].
+ apply tail_safe_code; exact (copy_pc 4606 _ (copy_control_all 4606 ltac:(lia))).
Qed.
End Trace.

Theorem initial_bootstrap_price {F} input (io : ffi_state F) :
exists cost ms, cost <= 23077 /\
ClockShift (machineConfig baselineSubmission) io cost (initialState baselineSubmission input) ms /\
target_state_rel riscvTarget bootstrapEndpoint ms.
Proof.
destruct (bootstrap_cost io _ baseline_machine_domain (baseline_initial_relation input))
as [cost [ms [bound [shift [rel domain]]]]].
exists cost,ms; rewrite (proj2 original_bootstrap_step_count) in bound. auto.
Qed.

Import GasLimit.
Import NatE Challenge Observations SourceSemantics.
Import Qz208.

Theorem finite_of_native_budget k : Certificate baselineSubmission infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
~ timed_out baselineSubmission (sourceFfi input) k ms) ->
Certificate (with_budget baselineSubmission (23077+k)) (finite (23077+k)).
Proof.
intros baseline bounded. apply finite_of_target_budget; [exact baseline|].
intros input gas out events source covered timeout.
destruct (initial_bootstrap_price input (sourceFfi input)) as [n [ms [bound [shift rel]]]].
apply (bounded input gas out events source covered ms rel).
pose proof (timeout_downward baselineSubmission (sourceFfi input) (k+n) (23077+k) (initialState baselineSubmission input)
ltac:(lia) timeout) as T.
unfold timed_out in *. rewrite shift in T. exact T.
Qed.
End Qz214.

Module Qz215.
Import Base.
Import list.
Import sptree.
Import backend lab_filter lab_to_target.
Import CompilerConfig Sections.
Import BaselineCompiler.
Import Qz213.
Import Metadata.
Open Scope N_scope.

Definition filtered_guest := lab_filter.filter_skip Sections.sections.
Definition baseline_lab_config := lab_conf baselineBackendConfig.
Definition layout_ffis := TAKE baselineFirst baselineNames.
Definition guest_layout := remove_labels (init_clock baseline_lab_config) ac 0 LN layout_ffis filtered_guest.
Definition guest_dispatch_width :=
match guest_layout with Some (layout,_) => Some (reflected_lab_width layout) | None => None end.

(** Uses the same FFI prefix and section filtering as priced_lab_entry. *)
Example guest_dispatch_width_checked : guest_dispatch_width = Some 7.
Proof. vm_cast_no_check (eq_refl (Some 7)). Qed.
Local Opaque guest_layout.
End Qz215.

Module Qz216.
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
Import LabPrice Qz20e Qz20f Qz210 Qz211.
Import Qz212.

Import Qz213 Qz214 Qz208.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.


(** A simulated baseline Lab image cannot execute Install. Its machine
    configuration includes mapped writes, and the compiler invariant
    permits dynamic installation only with exclusively external FFIs. *)
Lemma baseline_lab_limits {F} p layout labs (s : labSem.state 64 config F) a ms :
state_rel (machineConfig baselineSubmission,(layout,(labs,p))) s a ms ->
@lab_limits F (labSem.code s) layout (reflected_lab_width layout).
Proof.
intro R. apply state_rel_iff in R.
assert (static : no_install layout).
{ destruct (sr_no_install_or_no_share_mem R) as [[_ only_ext]|N]; [|exact N].
exfalso. unfold is_true in only_ext. rewrite EVERY_Forall,Forall_forall in only_ext.
specialize (only_ext (SharedMem MappedWrite) ltac:(right; right; left; reflexivity)).
apply (proj1 (bool_decide_spec _)) in only_ext as [x E]; discriminate E. }
intros u C line fetched. split.
- unfold layout_price,reflected_lab_width. apply N.add_le_mono_l,N.Div0.div_le_mono.
pose proof (proj2 (layout_summary_sound layout) 0 (pc u)); lia.
- destruct line as [| |op w bs n]; try exact Logic.I.
destruct op; try exact Logic.I.
unfold asm_fetch in fetched. rewrite C in fetched.
pose proof (code_similar_IMP_asm_fetch_aux_line_similar (pc u) _ _ (sr_code_similar R)) as similar.
rewrite fetched in similar. destruct similar as [[bad _]|(x & y & E & Y & sim)]; [discriminate|].
injection E as <-. destruct y as [| |cmd w' bs' n']; cbn in sim; try contradiction.
subst cmd. exact (static _ _ _ _ Y).
Qed.

(** A Lab halt supplies the non-timeout needed by the baseline certificate.
    Simulation is preserved when the Lab clock is set to the proved bound. *)



Definition lab_submission_budget layout ticks := 23077 + reflected_lab_width layout * ticks.





(** Accept the clock chosen by the upstream compiler simulation. Only
    consumed Lab ticks enter the score. A halting instruction can observe
    the clock without decrementing it, hence the final extra dispatch. *)
Theorem finite_of_lab_consumption source layout consumed :
Certificate baselineSubmission infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
exists (s : labSem.state 64 config _) p labs a result t ticks,
labSem.code s = source /\ ffi s = sourceFfi input /\
state_rel (machineConfig baselineSubmission,(layout,(labs,p))) s a ms /\
oracle_tie (machineConfig baselineSubmission) ms s /\
labSem.evaluate (labSem.set_clock ticks s) = (Halt result,t) /\
ticks - clock t <= consumed) ->
Certificate (with_budget baselineSubmission (lab_submission_budget layout (1+consumed)))
(finite (lab_submission_budget layout (1+consumed))).
Proof.
intros baseline halts. apply finite_of_native_budget; [exact baseline|].
intros input G out events E Cov ms Rel.
destruct (halts input G out events E Cov ms Rel) as [s [p [labs [a [res [t [ticks [C [F [R [O [H spent]]]]]]]]]]]].
pose proof (baseline_lab_limits p layout labs s a ms R) as limits. rewrite C in limits.
destruct (layout_spent_bound p layout labs source _ limits (labSem.set_clock ticks s) (Halt res) t C H
ltac:(discriminate) (machineConfig baselineSubmission) a ms eq_refl
(oracle_tie_clock _ _ _ _ O) (state_rel_clock _ _ _ _ _ R)) as [cost [ms' [B run]]].
change (clock (labSem.set_clock ticks s)) with ticks in B.
assert (budget : cost <= reflected_lab_width layout*(1+consumed)).
{ eapply N.le_trans; [exact B|apply N.mul_le_mono_l]; lia. }
pose proof (targetProps.evaluate_clock_le _ _ _ _ _ _ _ _ run ltac:(discriminate) budget) as done_.
change (labSem.ffi (labSem.set_clock ticks s)) with (labSem.ffi s) in done_.
unfold timed_out; rewrite <- F,done_; discriminate.
Qed.
End Qz216.

Module Qz217.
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
Import LabPrice Qz20e Qz20f Qz210 Qz211.
Import Qz212.

Import Qz213 Qz214 Qz208.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.


Import Qz215 Qz216.
Local Opaque guest_layout filtered_guest.

Definition scored_guest_layout := match guest_layout with Some (layout,_) => layout | None => [] end.
Lemma scored_guest_width : reflected_lab_width scored_guest_layout = 7.
Proof.
pose proof guest_dispatch_width_checked as W. unfold guest_dispatch_width in W.
unfold scored_guest_layout. destruct guest_layout as [[layout labs]|]; [injection W; auto|discriminate W].
Qed.

Definition guest_native_budget ticks := 23077 + 7*(1+ticks).
Theorem finite_of_guest_lab_consumption consumed :
Certificate baselineSubmission infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
exists (s : labSem.state 64 config _) layout labs p a result t ticks,
guest_layout = Some (layout,labs) /\ labSem.code s = filtered_guest /\
ffi s = sourceFfi input /\
state_rel (machineConfig baselineSubmission,(layout,(labs,p))) s a ms /\
oracle_tie (machineConfig baselineSubmission) ms s /\
labSem.evaluate (labSem.set_clock ticks s) = (Halt result,t) /\ ticks - clock t <= consumed) ->
Certificate (with_budget baselineSubmission (guest_native_budget consumed)) (finite (guest_native_budget consumed)).
Proof.
intros baseline runs.
replace (guest_native_budget consumed) with (lab_submission_budget scored_guest_layout (1+consumed))
by (unfold lab_submission_budget,guest_native_budget; rewrite scored_guest_width; reflexivity).
apply (finite_of_lab_consumption filtered_guest scored_guest_layout consumed baseline).
intros input gas out events source cov ms R.
destruct (runs input gas out events source cov ms R) as
(s & layout & labs & p & a & result & t & ticks & E & cod & F & rel & oracle & halt & spent).
exists s,p,labs,a,result,t,ticks. unfold scored_guest_layout. rewrite E. exact (conj cod (conj F (conj rel (conj oracle (conj halt spent))))).
Qed.
End Qz217.

Module Qz218.
Import Base.
Import arithmetic.
Import Qz217 Qz23.
Open Scope N_scope.

Definition lab_budget_from_attempt attempt :=
7313*(114948*SUC(source_overhead+attempt)+1)+7312.

Definition native_budget_from_attempt attempt :=
guest_native_budget (lab_budget_from_attempt attempt).



(** Strict comparison against the checked-out evm.fast submission/claim.json. *)
End Qz218.

Module Qz219.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz80.
Import Qz81.
Section Regions.
Variable marks:prog 64->option N.
Variable loop:exp 64->prog 64->option N.
Variable callee:mlstring->option N.
Fixpoint region_quote (p:prog 64) :=
match marks p with Some n=>Some n|None=>
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>region_quote b
| Seq a b=>sum_grades (region_quote a) (region_quote b)
| If _ a b=>both_cost N.max (region_quote a) (region_quote b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>sum_grades (callee f) (region_quote b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end) end.
Lemma region_quote_sound {F} valid safe
(step:forall p (s:state 64 F) q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u):
contextual_env valid callee -> forall p n, region_checks valid marks p -> context_checks valid safe loop p ->
region_quote p=Some n -> contextual_budget valid p n.
Proof. apply (contextual_quote_core valid safe step marks loop callee region_quote);intros [];reflexivity. Qed.
End Regions.
Fixpoint marked_regions (marks:prog 64->option N) (p:prog 64) : list (prog 64*N) :=
match marks p with Some n=>[(p,n)]|None=>match p with
| Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>marked_regions marks b
| _=>[] end end.
Lemma listed_regions_sound {F} (valid:prog 64->state 64 F->Prop) marks :
forall p,(forall q n,In (q,n) (marked_regions marks p) -> contextual_budget valid q n) ->
region_checks valid marks p.
Proof.
fix IH 1;intros p;destruct p;cbn [marked_regions region_checks];destruct(marks _) eqn:M;intros All;
try solve [apply All;left;reflexivity|exact I|apply IH,All|split;apply IH;intros;apply All,in_or_app;auto].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH,All.
Qed.
End Qz219.

Module Qz21a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Fixpoint find_swap (p:prog 64):option(prog 64):=match p with
|Dec k _ _ q=>if bool_decide(k=strlit "t") then Some p else find_swap q
|DecCall _ _ _ _ q|While _ q=>find_swap q
|Seq a b=>match find_swap a with Some s=>Some s|None=>find_swap b end
|_=>None end.
Definition swap_local dst src:prog 64:=Assign Local (strlit dst) (Var Local(strlit src)).
Definition polynomial_swap:=Dec(strlit "t") One (Var Local(strlit "r0"))
(Seq(swap_local "r0" "r1")(Seq(swap_local "r1" "t")(Seq(swap_local "t" "s0")
(Seq(swap_local "s0" "s1")(Seq(swap_local "s1" "tmp")(swap_local "tmp" "t")))))).



Import Qz1c Qz4d.
Local Opaque evaluate.
Lemma swap_step {F} dst src w (s t:state 64 F):
has_word s (strlit src) w ->evaluate(swap_local dst src,s)=(None,t) ->
t=set_var(strlit dst)(ValWord w)s.
Proof. intros W E;destruct(assignment_state _ _ _ _ E) as (v & Read & ->);change (FLOOKUP(locals s)(strlit src)=Some v) in Read;rewrite W in Read;congruence. Qed.
Ltac swap_lookup:=unfold has_word in *;cbn [set_var upd_locals locals set_locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Lemma polynomial_swap_result {F} (s t:state 64 F) a b x y temp :
has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "s0") x ->
has_word s (strlit "s1") y ->has_word s (strlit "tmp") temp ->
evaluate(polynomial_swap,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "s0") y /\
has_word t (strlit "s1") temp /\has_word t (strlit "tmp") x /\ memory t=memory s.
Proof.
intros A B X Y Tmp E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & V & Steps & ->).
change (FLOOKUP(locals s)(strlit "r0")=Some v) in V;rewrite A in V;injection V as <-.
repeat lazymatch type of Steps with evaluate(Seq (swap_local ?dst ?src) ?tail,?st)=(None,?last)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let Tail:=fresh "Tail" in destruct(seq_done _ _ _ _ Steps) as (mid & Step & Tail);clear Steps;rename Tail into Steps;
let w:=lazymatch src with "r1"=>constr:(b)|"t"=>constr:(a)|"s0"=>constr:(x)|"s1"=>constr:(y)|"tmp"=>constr:(temp) end in
let L:=fresh in assert(L:has_word st (strlit src) w) by swap_lookup;
rewrite(swap_step dst src w st mid L Step) in Steps;clear Step L end.
lazymatch type of Steps with evaluate(swap_local ?dst ?src,?st)=(None,u)=>
let L:=fresh in assert(L:has_word st (strlit src) x) by swap_lookup;
rewrite(swap_step dst src x st u L Steps) end.
unfold has_word,leave_local;cbn [locals set_locals];repeat split;
rewrite FLOOKUP_pan_res_var_thm;cbn [locals set_var upd_locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition polynomial_rank {F} (s:state 64 F) base:=
match highest_slot s base 13 with Some j=>j+1|None=>0 end.
Lemma polynomial_rank_high {F} (s:state 64 F) base cutoff : zero_suffix s base cutoff ->polynomial_rank s base<=cutoff.
Proof.
intros High;unfold polynomial_rank;pose proof(highest_slot_spec s base 13) as Spec.
destruct(highest_slot s base 13) as [d|];[destruct Spec as (Small & Nonzero & _)|lia].
change (d<13) in Small;destruct(N.lt_ge_cases d cutoff);[lia|];exfalso;apply Nonzero;intros k K;apply High;lia.
Qed.
Lemma polynomial_rank_lower {F} (s:state 64 F) base n : n<13 -> ~empty_slot s base n ->n<polynomial_rank s base.
Proof.
intros Small NZ;unfold polynomial_rank;pose proof(highest_slot_spec s base 13) as Spec.
destruct(highest_slot s base 13) as [d|].
- destruct Spec as (_ & _ & High);destruct(N.le_gt_cases n d);[lia|];contradiction(NZ (High n ltac:(change(d<n<13);lia))).
- exact(False_rect _ (NZ (Spec n Small))).
Qed.
Lemma certified_remainder_rank {F} (s:state 64 F) base n v :
degree_certificate s base n v ->polynomial_rank s base<=n.
Proof.
intros [(_ & Zero)|(d & Smaller & _ & _ & High)].
- pose proof(polynomial_rank_high _ _ _ Zero);lia.
- pose proof(polynomial_rank_high _ _ _ High);lia.
Qed.
Definition divisor_rank {F} (s:state 64 F):=match FLOOKUP(locals s)(strlit "r1") with
|Some(Val(Word b))=>polynomial_rank s b|_=>0 end.
Lemma rank_same_memory {F} (s t:state 64 F) base:memory s=memory t ->polynomial_rank s base=polynomial_rank t base.
Proof.
intro Mem;unfold polynomial_rank;assert(E:forall n,highest_slot s base n=highest_slot t base n).
{ induction n;[reflexivity|];cbn [highest_slot];destruct(decide(empty_slot s base (N.of_nat n))) as [Es|Ns], (decide(empty_slot t base (N.of_nat n))) as [Et|Nt];try congruence.
- exfalso;apply Nt;intros k K;specialize(Es k K);unfold coefficient_cell in Es|-*;rewrite <-Mem;exact Es.
- exfalso;apply Ns;intros k K;specialize(Et k K);unfold coefficient_cell in Et|-*;rewrite Mem;exact Et. }
rewrite E;reflexivity.
Qed.
(** Inner division produces a remainder of degree below the current divisor.
    After the register rotation that remainder becomes the next divisor. *)
End Qz21a.

Module Qz21b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Qz12b Qz12c Qz124 Qzf0 Qz42 Qz139 Qz1c Qza1 Qz21a.
Local Opaque evaluate guest_table.
Lemma bounded_submul_preserves {F} (s t:state 64 F) dst shift n ret addr :
code s=guest_table ->has_word s (strlit "a") dst ->has_word s (strlit "s")(n2w shift) ->
has_word s (strlit "db")(n2w n) ->shift+n<13 ->
(forall j,j<13 ->outside_slot dst addr j) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C A S Db Cap Away E.
set(P:=fun (_:N)(u:state 64 F)=>code u=guest_table /\ has_word u (strlit "a") dst /\
has_word u (strlit "s")(n2w shift) /\ memory u addr=memory s addr).
assert(Start:P 0 (set_var(strlit "i")(ValWord(n2w 0))s)).
{ unfold P,has_word;cbn [set_var upd_locals set_locals locals code];try rewrite !FLOOKUP_UPDATE;auto. }
assert(Step:forall i (u v:state 64 F),i<=n ->has_word u (strlit "i")(n2w i) ->P i u ->
evaluate(snd submul_loop,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Le Idx (Cod & Ptr & Sh & Keep) Run;unfold P.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cod)|].
split;[unfold has_word;rewrite(framed_sound (strlit "a") (snd submul_loop) eq_refl _ _ _ Run Logic.I);exact Ptr|].
split;[unfold has_word;rewrite(framed_sound (strlit "s") (snd submul_loop) eq_refl _ _ _ Run Logic.I);exact Sh|].
rewrite <-Keep;exact(submul_iteration_other (dec_clock u) v dst shift i Cod Ptr Sh Idx Run addr (Away (shift+i) ltac:(lia))). }
destruct(submul_routine_fold n P s t ret ltac:(lia) Db Start Step E) as (last & (_ & _ & _ & K) & Mem);rewrite Mem;exact K.
Qed.

Import asm.

Import lemmas.
Import extra.
Import Qz8f Qzdd.
Definition update_submul:prog 64:=panLang.Call (Some(None,None))(strlit "fq_poly_submul")
[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");
Op asm.Sub [panLang.Const(n2w 12);Var Local(strlit "j")]].
Lemma update_submul_other {F} (s t:state 64 F) tmp j addr :
code s=guest_table ->has_word s (strlit "tmp") tmp ->has_word s (strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->outside_slot tmp addr i) ->evaluate(update_submul,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Tmp,Idx in Args.
destruct(FLOOKUP(locals s)(strlit "s1")) as [s1|],(FLOOKUP(locals s)(strlit "qj")) as [qj|];try discriminate Args;injection Args as <-.
assert (Sub:(n2w 12-n2w j:word 64)%w=n2w(12-j)) by (replace 12 with ((12-j)+j) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring).
assert (Decl:FLOOKUP guest_table(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Comb [One;One;One;One]);(strlit "s",One);(strlit "db",One)],(function_body guestFn_fq_poly_submul,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>refine(bounded_submul_preserves entry mid tmp j (12-j) ret addr C eq_refl eq_refl _ ltac:(lia) Away Body) end.
change (Some(@ValWord 64 (n2w 12-n2w j)%w)=Some(ValWord(n2w(12-j))));rewrite Sub;reflexivity.
Qed.

Import Qz82 Qz55 Qzd6 Qz7f.
Fixpoint find_j_loop (p:prog 64):option(prog 64):=match p with
|While (Cmp asm.Lower (Var Local k) _) b=>if bool_decide(k=strlit "j") then Some p else find_j_loop b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>find_j_loop b
|Seq a b=>match find_j_loop a with Some q=>Some q|None=>find_j_loop b end|_=>None end.
Definition update_test:=Cmp asm.Equal (Var Local(strlit "qz")) (panLang.Const(n2w 0)):exp 64.
Definition update_guard:=Cmp asm.Lower (Var Local(strlit "j")) (panLang.Const(n2w 13)):exp 64.
Definition update_increment:=panLang.Assign Local (strlit "j") (Op asm.Add [Var Local(strlit "j");panLang.Const(n2w 1)]):prog 64.
Definition update_body:=Dec(strlit "qj")(Comb [One;One;One;One])
(panLang.Load (Comb [One;One;One;One])(Op asm.Add [Var Local(strlit "q");Panop Mul [Var Local(strlit "j");panLang.Const(n2w 32)]]))
(DecCall(strlit "qz") One (strlit "u256_is_zero") [Var Local(strlit "qj")]
(Seq(If update_test update_submul panLang.Skip) update_increment)).


Lemma update_body_other {F} (s t:state 64 F) tmp j addr:
code s=guest_table ->has_word s (strlit "tmp") tmp ->has_word s (strlit "j")(n2w j) ->j<13 ->
(forall i,i<13 ->outside_slot tmp addr i) ->evaluate(update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Tmp Idx Cap Away E.
destruct(normal_decl _ _ _ _ _ _ E) as (val & z & Read & Bind & ->).
destruct(normal_bind _ _ _ _ _ _ _ Bind) as (vs & b & ls & rt & zero & mid & last & Args & Look & Test & Tail & ->).
lazymatch type of Test with evaluate(_,?entry)=_=>set (st:=entry) in * end.
change (code (set_var (strlit "qj") val s)) with (code s) in Look;rewrite C in Look.
assert(Mid:memory mid=memory s).
{ pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero") eq_refl vs b ls rt Look st mid _ C Test) as P;exact (f_equal fst P). }
lazymatch type of Tail with evaluate(_,?entry)=_=>set (cont:=entry) in * end.
assert(Cc:code cont=guest_table) by (change (code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
assert(D:has_word cont (strlit "tmp") tmp /\ has_word cont (strlit "j")(n2w j)) by
(unfold cont,has_word;cbn [locals upd_locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as (T & J);destruct(seq_done _ _ _ _ Tail) as (u & Guard & Inc).
destruct(assignment_state _ _ _ _ Inc) as (v & _ & ->);change (memory u addr=memory s addr);rewrite <-Mid.
change (memory u addr=memory cont addr).
destruct(if_or_skip _ _ _ _ Guard) as [(w & _ & _ & Step)| ->];[exact(update_submul_other _ _ _ _ _ Cc T J Cap Away Step)|reflexivity].
Qed.

Import Qz2 Qz12d.
Theorem update_loop_other {F} (s t:state 64 F) tmp addr :
code s=guest_table ->has_word s (strlit "tmp") tmp ->(forall i,i<13 ->outside_slot tmp addr i) ->
evaluate(While update_guard update_body,s)=(None,t) ->memory t addr=memory s addr.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t Fuel C Tmp Away E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s update_guard) as [[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active;[|injection E as <-;reflexivity].
assert(NZ:w<>n2w 0) by (intro Z;subst w;discriminate Active).
destruct(lower_true _ _ _ _ G NZ) as (index & upper & Idx & [= <-] & Less).
change (w2n index<13) in Less;pose proof Idx as J;rewrite <-(n2w_w2n index) in J.
destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(update_body,dec_clock s)) as [[res|] mid] eqn:Step.
{ pose proof(falls_through_sound update_body eq_refl _ _ _ Step);destruct res;contradiction || discriminate E. }
assert(Keep:has_word mid (strlit "tmp") tmp) by (unfold has_word;rewrite(framed_sound (strlit "tmp") update_body eq_refl _ _ _ Step Logic.I);exact Tmp).
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
rewrite(IH (clock mid) ltac:(lia) mid t eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Keep Away E).
exact(update_body_other (dec_clock s) mid tmp (w2n index) addr C Tmp J Less Away Step).
Qed.
Corollary update_preserves_array {F} (s t:state 64 F) tmp base :
code s=guest_table ->has_word s (strlit "tmp") tmp ->array_disjoint tmp base ->
evaluate(While update_guard update_body,s)=(None,t) ->
forall j k,j<13 ->k<4 ->coefficient_cell t base j k=coefficient_cell s base j k.
Proof.
intros C T Apart Loop j k J K;apply(update_loop_other _ _ tmp _ C T);[|exact Loop].
intros i I;exact(Apart i j k I J K).
Qed.
End Qz21b.

Module Qz21c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz139 Qz145 Qzcf Qz80 Qz7f Qzc Qz10 Qzcb Qz18 Qzc7 Qzf0.
Import Qz146 Qz12f Qzcd Qz11.
Lemma fixed_degree_call_work {F} key : @fine_budget F statement_steps (degree_call key)
(statement_steps(degree_call key)+degree_work 13).
Proof.
intros s r t k M E Nt W;unfold degree_call in W,E;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
cbn [extra.OPT_MMAP eval] in E,W;destruct (FLOOKUP(locals s) key) as [ptr|];[|injection W as <-;change (4<=4+degree_work 13);vm_compute;discriminate || reflexivity].
assert (D:FLOOKUP guest_table (strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
unfold lookup_code in E,W;rewrite (proj1 M),D in E,W;cbn [option.OPTION_BIND Basics.compose] in E,W;match type of W with context [if (?a && ?b)%bool then _ else _]=>destruct (a && b)%bool end;[|injection W as <-;change (4<=4+degree_work 13);vm_compute;discriminate || reflexivity].
destruct (clock s=?0);[injection W as <-;change (4<=4+degree_work 13);vm_compute;discriminate || reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of W with context [evaluate(?body,?st)]=>set (entry:=st) in *;destruct (evaluate(body,entry)) as [out u] eqn:B;
destruct (source_work_total statement_steps body entry) as [h H];rewrite H in W end.
assert (Ok:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
assert (Nn:has_word entry (strlit "n") (n2w 13)) by reflexivity.
pose proof(fq_poly_degree_work entry (n2w 13) M Nn out u h B Ok H) as Cost.
destruct out as [res|];[destruct res|];injection W as <-;change (statement_steps(degree_call key)+(h+0)<=statement_steps(degree_call key)+degree_work 13).
all:change (h<=degree_work 13) in Cost;lia.
Qed.
Definition cf_store:=panLang.Store quotient_address (Var Local(strlit "cf")).
Definition cf_bind:=match division_iteration with Dec _ _ _ bind=>bind|_=>panLang.Skip end.
Definition degree13_price:=statement_steps(degree_call(strlit "r0"))+degree_work 13.
End Qz21c.

Module Qz21d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz139 Qz145 Qzcf Qz80 Qz7f Qzc Qz10 Qzcb Qz18 Qzc7 Qzf0.
Import Qz146 Qz12f Qzcd Qz11.
Import Qz21c Qz147 Qz107.
Definition bounded_body_quote:=option_map (fun mul=>(1+operand_steps top_load)+(statement_steps cf_bind+(mul+
(1+(statement_steps cf_store+(1+((statement_steps poly_submul_call+44027)+degree13_price))))))) (normal_lookup scalar_table (strlit "fq_mul")).
Lemma bounded_division_body {F} (s:state 64 F) n price : bounded_body_quote=Some price -> n<13 ->
mapped s -> has_word s (strlit "d1") (n2w n) -> Qzcb.work_at s division_iteration price.
Proof.
unfold bounded_body_quote;destruct (normal_lookup scalar_table (strlit "fq_mul")) as [mul|] eqn:Mq;[|discriminate];intros [= <-] Cap M D1.
set (rest:=1+(statement_steps cf_store+(1+((statement_steps poly_submul_call+44027)+degree13_price)))).
refine (checked_declare (strlit "top") quad_shape top_load cf_bind s (statement_steps cf_bind+(mul+rest)) _).
intros v V Shape;set (st:=set_var (strlit "top") v s).
refine (scoped_cost st (strlit "cf") quad_shape (strlit "fq_mul") [Var Local(strlit "top");Var Local(strlit "linv")] (Seq cf_store division_tail) mul rest M _).
intros vs p ls sh Args Look entry.
assert (Decl:FLOOKUP guest_table (strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change (code st) with (code s) in Look;rewrite (proj1 M),Decl in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
split;[intros r t k;exact (@scalar_table_sound F _ _ _ _ _ Decl Mq entry r t k M)|].
intros ret u Run;set (mid:=set_var (strlit "cf") ret (set_locals (locals st) u)).
assert (Mu:mapped mid) by exact (mapped_preserved _ entry u _ Run M).
apply (seq_after_work mid cf_store division_tail (statement_steps cf_store) (1+((statement_steps poly_submul_call+44027)+degree13_price))).
- intros r t k;exact (@normal_quote_sound F no_prices empty_prices_sound cf_store _ eq_refl mid r t k Mu).
- intros z Store;assert (Mz:mapped z) by exact (mapped_preserved _ mid z _ Store Mu).
assert (Dz:has_word z (strlit "d1") (n2w n)).
{ unfold has_word;rewrite (proj1(store_keeps_bindings _ _ _ _ Store));unfold mid,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact D1. }
apply sequence_work_at;[exact Mz|exact (submul_site_work z n Mz Cap Dz)|exact (@fixed_degree_call_work F (strlit "r0"))].
Qed.
End Qz21d.

Module Qz21e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qzfe Qzff Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz115 Qz109 Qzd6 Qzdb Qzda.
Import Qz116 Qz5 Qz3 Qzdd Qz48 Qz101.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qzdb Qzdc Qz102 Qz10b Qz100 Qzd9.
Import Qz117 Qz109.
Import Qz118 Qz11b Qz10a Qz11c.
Import Qz11a Qz11d Qz108.
Import Qz11e Qzea Qz119.
Import Qzd0 Qz11f Qz120 Qze8 Qze9.
Import Qz1c Qz121 Qz122 Qz82 Qz55 Qz40 Qz124 Qz41 Qz56.
Import Qz125 Qz129 Qz128.
Import Qz12a Qz68 Qz26.
Import Qz4d Qz12b Qz42 Qzf0 Qz73.
Import Qz12c Qz4a.
Import Qzc9 Qz12d Qz131 Qz132 Qz6e Qz6d Qz130 Qz12e.
Import byte alignment.
Import Qz134 Qz135.
Import Qz136.

Import Qz137 Qz8f.
Import Qz138 Qz51.
Import Qz139 Qz145 Qzcf Qz80 Qz7f Qzc Qz10 Qzcb Qz18 Qzc7 Qzf0.
Import Qz146 Qz12f Qzcd Qz11.
Import Qz21c Qz147 Qz107.
Import Qz21d.
Lemma ranked_degree_weaken {F} (s:state 64 F) base a b v : a<=b -> degree_certificate s base a v -> degree_certificate s base b v.
Proof. intros Le [Z|(d & D & E & NZ & H)];[left;exact Z|right;exists d;split;[lia|auto]]. Qed.
Lemma small_signed_guard {F} (s:state 64 F) d n : d<13 -> n<13 ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
eval s division_guard=Some(ValWord(if n<=?d then n2w 1 else n2w 0)).
Proof.
intros D Nn L R;cbn [division_guard eval];rewrite L,R;cbn [word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 d);[lia|];destruct (N.leb_spec 9223372036854775808 n);[lia|].
destruct (Z.ltb_spec (Z.of_N d) (Z.of_N n)),(N.leb_spec n d);lia || reflexivity.
Qed.
Lemma sentinel_guard {F} (s:state 64 F) n : n<13 ->
has_word s (strlit "d0") (n2w 0-n2w 1)%w -> has_word s (strlit "d1") (n2w n) ->
eval s division_guard=Some(ValWord(n2w 0)).
Proof.
intros Nn L R;cbn [division_guard eval];rewrite L,R;cbn [word_cmp ValWord];rewrite word_lt_Zs.
change (Zs (n2w 0-n2w 1:word 64)%w) with (-1)%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by (change (n<18446744073709551616);lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 n);[lia|].
destruct (Z.ltb_spec (-1) (Z.of_N n));[reflexivity|lia].
Qed.
Theorem division_exit {F} (s t:state 64 F) dst src qb n lead inverse value :
n<13 -> lead<bn_prime -> fq_inv_result lead inverse -> array_disjoint dst src -> array_disjoint qb dst -> array_disjoint qb src ->
division_context s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> degree_certificate s dst 13 value ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
division_context t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ degree_certificate t dst n v.
Proof.
intros Cap Lb Inv Apart Qd Qs;remember (clock s) as fuel eqn:Fuel;revert s value Fuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as (M & D & S & Q & D1 & LX & Lead & Rd & Rs & Ac).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct Cert as [(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite (sentinel_guard s n Cap D0 D1) in E;change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead (conj Rd (conj Rs Ac)))))))))|eexists;split;[exact D0|left;auto]].
- rewrite (small_signed_guard s d n Db Cap D0 D1) in E;destruct (N.leb_spec n d) as [Active|Exit].
2:{ change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead (conj Rd (conj Rs Ac)))))))))|exists (ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct (evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof (falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct (division_iteration_result (dec_clock s) u dst src qb d n lead inverse (proj1 M) D S Q D0 D1 LX Inv (conj Active Db) Lead Lb Rd Rs Apart Qd Qs Ac High Run) as (v & V & Next & Du & Su & Lu).
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply (IH (clock u) ltac:(lia) u v eq_refl);[|exact V|apply (ranked_degree_weaken u dst d 13 v);[lia|exact Next]|exact E].
split;[exact (mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _ =>split;[unfold has_word;rewrite (framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite (framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|split;[exact Du|split;[exact Su|]]].
destruct (evaluate_invariants _ _ _ _ Run) as (Dom & _);unfold accessible_coefficients;rewrite Dom;exact Ac.
Qed.
End Qz21e.

Module Qz21f.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Qz12b Qz12c Qz124 Qzf0 Qz42 Qz139 Qz1c Qza1 Qz21a.
Local Opaque evaluate guest_table.
Import Qz21b Qzfd Qz9d Qz12d Qz4a.
Import lemmas.
Import extra.
Import Qz8f.
Definition temporary_copy:=panLang.Call (Some(None,None))(strlit "memcpy")
[Var Local(strlit "tmp");Var Local(strlit "s0");Const(n2w 416)]:prog 64.
Definition rotate_after_division:=Seq temporary_copy (Dec(strlit "j") One (Const(n2w 0))
(Seq(While update_guard update_body) polynomial_swap)).
Fixpoint after_division (p:prog 64):option(prog 64):=match p with
|Seq(While (Cmp _ (Var Local k) (Var Local l)) _) q =>
if bool_decide(k=strlit "d0") && bool_decide(l=strlit "d1") then Some q else after_division q
|Seq a b=>match after_division a with Some q=>Some q|None=>after_division b end
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>after_division q|_=>None end.


Definition separated_ranges (a b:word 64):=w2n a+416<=w2n b \/ w2n b+416<=w2n a.
Lemma temporary_copy_cells {F} (s t:state 64 F) tmp base :
code s=guest_table ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 ->w2n base+416<dimword 64 ->separated_ranges tmp base ->
evaluate(temporary_copy,s)=(None,t) ->forall j k,j<13 ->k<4 ->
coefficient_cell t base j k=coefficient_cell s base j k.
Proof.
intros C T Room Broom Sep E j k J K;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args.
destruct(FLOOKUP(locals s)(strlit "s0")) as [src|];[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look. rewrite C,D in Look. destruct (_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(copied_range st mid tmp 416 ret eq_refl eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Body) as Copy end.
apply Copy;rewrite frame_slot_offset by lia;unfold separated_ranges in Sep;lia.
Qed.

Definition stable_coefficients {F} (s t:state 64 F) base:=forall j k,j<13 ->k<4 ->
coefficient_cell t base j k=coefficient_cell s base j k.
Lemma rank_stable {F} (s t:state 64 F) base : stable_coefficients s t base ->polynomial_rank t base=polynomial_rank s base.
Proof.
intro Cells;unfold polynomial_rank.
assert(E:forall n,(n<=13)%nat ->highest_slot t base n=highest_slot s base n).
{ induction n;intro B;[reflexivity|];cbn [highest_slot].
assert(L:N.of_nat n<13) by lia.
destruct(decide(empty_slot t base (N.of_nat n))) as [T|T],(decide(empty_slot s base (N.of_nat n))) as [S|S];try reflexivity;try solve[apply IHn;lia].
- exfalso;apply S;intros k K;rewrite <-(Cells _ _ L K);exact(T k K).
- exfalso;apply T;intros k K;rewrite (Cells _ _ L K);exact(S k K). }
rewrite E by lia;reflexivity.
Qed.
Theorem euclid_rotation_result {F} (s t:state 64 F) a b x y tmp :
code s=guest_table ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 ->evaluate(rotate_after_division,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "s0") y /\
has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x /\
(forall base,w2n base+416<dimword 64 ->separated_ranges tmp base ->stable_coefficients s t base).
Proof.
intros C A B X Y Tmp Room E;destruct(seq_done _ _ _ _ E) as (v & Copy & Decl).
destruct(normal_decl _ _ _ _ _ _ Decl) as (j & z & [= <-] & Tail & ->).
set(st:=set_var (strlit "j") (ValWord(n2w 0)) v) in *.
destruct(seq_done _ _ _ _ Tail) as (u & Loop & Swap).
assert(Cv:code v=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ Copy);exact C).
assert(Loc:forall k,framed k (While update_guard update_body)=true -> k<>strlit "j" ->
FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Fr Diff;rewrite(framed_sound _ _ Fr _ _ _ Loop Logic.I);unfold st;cbn [locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Same|_];[congruence|];exact(framed_sound k temporary_copy eq_refl _ _ _ Copy Logic.I). }
assert(U:has_word u (strlit "r0") a /\has_word u (strlit "r1") b /\has_word u (strlit "s0") x /\has_word u (strlit "s1") y /\has_word u (strlit "tmp") tmp).
{ unfold has_word;repeat split;rewrite Loc by (reflexivity || discriminate);assumption. }
destruct U as (Au & Bu & Xu & Yu & Tu);destruct(polynomial_swap_result _ _ _ _ _ _ _ Au Bu Xu Yu Tu Swap) as (A' & B' & X' & Y' & T' & Mem).
repeat split;try solve[eapply leave_word;[discriminate|assumption]].
intros base R Sep i k I K;change (coefficient_cell z base i k=coefficient_cell s base i k).
unfold coefficient_cell at 1;rewrite Mem;fold(coefficient_cell u base i k).
assert(Tst:has_word st (strlit "tmp") tmp).
{ unfold has_word,st;cbn [locals set_var upd_locals set_locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound (strlit "tmp") temporary_copy eq_refl _ _ _ Copy Logic.I);exact Tmp. }
assert(D:array_disjoint tmp base) by (apply array_disjoint_ranges;unfold separated_ranges in *;lia).
rewrite(update_preserves_array st u tmp base Cv Tst D Loop i k I K).
exact(temporary_copy_cells s v tmp base C Tmp Room R Sep Copy i k I K).
Qed.

Import Qz21e Qz146 Qz129 Qzfe Qz134.
Definition reduce_then_rotate:=Seq(While division_guard division_iteration) rotate_after_division.
Lemma stable_reduced_array {F} (s t:state 64 F) base:
stable_coefficients s t base ->reduced_array s base ->reduced_array t base.
Proof.
intros Same Valid i I;destruct(Valid i I) as (x & Slot & Bound);exists x;split;[|exact Bound].
exact(slot_cells_transfer s t base i x (fun k K=>Same i k I K) Slot).
Qed.
End Qz21f.
