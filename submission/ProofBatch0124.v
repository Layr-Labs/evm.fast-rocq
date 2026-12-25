From Candidate Require Import ProofBatch0085 ProofBatch0048 ProofBatch0040 ProofBatch0036 ProofBatch0010 ProofBatch0002 ProofBatch0063 ProofBatch0059 ProofBatch0000 ProofBatch0007 ProofBatch0004 ProofBatch0024 ProofBatch0082 ProofBatch0034 ProofBatch0078 ProofBatch0021 ProofBatch0001 ProofBatch0051 ProofBatch0039 ProofBatch0068 ProofBatch0073 ProofBatch0035 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0052 ProofBatch0031 ProofBatch0038 ProofBatch0022 ProofBatch0043 ProofBatch0056 ProofBatch0072 ProofBatch0006 ProofBatch0053 ProofBatch0086 ProofBatch0087 ProofBatch0041 ProofBatch0071 ProofBatch0029 ProofBatch0044 ProofBatch0088 ProofBatch0030 ProofBatch0050 ProofBatch0003 ProofBatch0058 ProofBatch0123 ProofBatch0025 ProofBatch0067 ProofBatch0060 ProofBatch0054 ProofBatch0057 ProofBatch0014 ProofBatch0012 ProofBatch0074 ProofBatch0070 ProofBatch0065 ProofBatch0069 ProofBatch0089 ProofBatch0090 ProofBatch0027 ProofBatch0117 ProofBatch0076 ProofBatch0013 ProofBatch0037 ProofBatch0045 ProofBatch0083 ProofBatch0081 ProofBatch0094 ProofBatch0104 ProofBatch0093 ProofBatch0075 ProofBatch0096 ProofBatch0066 ProofBatch0062 ProofBatch0100 ProofBatch0121 ProofBatch0120 ProofBatch0091 ProofBatch0122 ProofBatch0092 ProofBatch0106 ProofBatch0080 ProofBatch0064 ProofBatch0113 ProofBatch0077 ProofBatch0028 ProofBatch0005 ProofBatch0116 ProofBatch0042 ProofBatch0099 ProofBatch0084 ProofBatch0097 ProofBatch0112 ProofBatch0105 ProofBatch0115 ProofBatch0061 ProofBatch0101 ProofBatch0102 ProofBatch0103 ProofBatch0095 ProofBatch0098 ProofBatch0119.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require Lia.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From InitE.Baseline Require Submission.

Module Qz3080.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz8a9 Qz1e90 Qz1d77 Qz1e91 Qz1e92.

Import Qz1e93 Qz1e94 Qz1d8e Qz1e57 Qz1e95 Qz1e5b Qzcfc Qz3de Qzbcc Qz63.

Import Qz1d8f Qz1d6e Qz1e96.

Import Qz1e97 Qz1d76 Qz123d Qz1d4a Qz14b1 Qzfcf Qz1d6c.

Import Qz307e.
Import Qz307f Qz307d.
Theorem iteration_direct_order {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
w2n written+88<=w2n second ->calls_here site(strlit "htab_set")xs ->
lreach after_set_for gate authorization_iteration iter ->authorization_tables iter written second ->
lreach authorization_iteration iter site u ->(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->loop_query_registration gate written second ->
(forall q args,calls_here q(strlit "get_code")args ->reached_code_catalog after_set_for gate q args written second) ->
Qz81.entry_call u(strlit "htab_set")xs b ls rt ->has_word(set_locals ls(dec_clock u))(strlit "t")tab ->
has_word u(strlit "authority")key ->authorization_array_end u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(join_lexical_paths _ _ _ _ _ _ Iter Visit)as Path.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Iter)))as Mi.
destruct(iteration_setter_origin iter u site xs key written second Mi ltac:(lia) Init Visit Here K)
as(before & chosen & P & Seed & K0 & Test & Kc & NZ & Suffix).
destruct(valid_authority_paths _ gate before chosen key(join_lexical_paths _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond & Body).
assert(Bounds:forall local,local=written \/local=second ->
authorization_tables chosen written second /\authorization_array_end chosen local<=w2n key).
{ intros local Which;exact(registered_selected_key_bound start parent gate before chosen written second local key M Base Root Pre Warm W S Zero
Cond ltac:(lia) Which Seed K0 Test Kc NZ Cs Arena
(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh
(join_lexical_paths _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity) Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair & Bw).
pose proof(allcalls_reach _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:inserts_into(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)(lreach_reached _ _ _ _ Path)))as From.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat _ _ (path_code _ _ (proj1 M) _ _ From)Ent hs_lookup eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold has_word in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(has_word u(strlit "written")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 pair_local_scope))Path),W in Read;injection Read as <-.
exact(proj2(written_prefix_array_end start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bw Suffix Dest Cs Arena (fun q args x b ls rt Path Call Ent=>Queries q (strlit "account_exists") args x b ls rt
(join_lexical_paths _ _ _ _ _ _ Body Path) ltac:(vm_compute;reflexivity) Call Ent))).
- assert(Dest:inserts_into(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)(lreach_reached _ _ _ _ Path)))as From.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat _ _ (path_code _ _ (proj1 M) _ _ From)Ent hs_lookup eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold has_word in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(has_word u(strlit "set_for")tab)in Read.
unfold has_word in Read;rewrite(lreach_lkeep _ _ _ _ _ (proj2(proj2 pair_local_scope))Path),S in Read;injection Read as <-.
exact(proj2(second_prefix_array_end start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair
Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End Qz3080.

Module Qz3081.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz8a9 Qz1e90 Qz1d77 Qz1e91 Qz1e92.

Import Qz1e93 Qz1e94 Qz1d8e Qz1e57 Qz1e95 Qz1e5b Qzcfc Qz3de Qzbcc Qz63.

Import Qz1d6e Qz14b1.
Import Qz31f Qz307f.
Definition iteration_binding(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition iteration_leaf(p:prog 64):=iteration_binding p ||pure_statement p.
Example iteration_traversal_checks:
invariant_check iteration_leaf(fun _=>false)after_set_for=true /\
forallb(fun p=>negb(iteration_leaf p) || forallb(fun q=>negb(auth_while q))(subs p))(subs after_set_for)=true /\
List.filter iteration_binding(subs after_set_for)=[authorization_iteration] /\
List.filter(immediate_mark iteration_binding)(subs after_set_for)=[authorizations_loop] /\
inside_mark iteration_binding pair_setter after_set_for=true /\
invariant_check pair_leaf pair_callee authorization_iteration=true /\
forallb(fun p=>negb(pair_leaf p) || forallb(fun q=>negb(pair_setter q))(subs p))(subs authorization_iteration)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma lexical_parent_mark {F} mark p(s:state 64 F) q u:
lchild p s q u ->mark q=true ->immediate_mark mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[immediate_mark];try exact M;
try (apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.

Lemma binding_parent {F} root(start t:state 64 F) q mark parent:
mark root=false ->List.filter(immediate_mark mark)(subs root)=[parent] ->
lreach root start q t ->mark q=true ->exists s,lreach root start parent s /\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(immediate_mark mark)(subs root)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(lexical_parent_mark _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.

Theorem iteration_entry_pair {F}(gate iter:state 64 F)written second:
mapped gate ->w2n written<=w2n second ->authorization_tables gate written second ->
(forall x,lreach after_set_for gate authorization_iteration x ->
forall r t,authorization_tables x written second ->evaluate(authorization_iteration,x)=(r,t) ->
launch_flow r ->authorization_tables t written second) ->
lreach after_set_for gate authorization_iteration iter ->authorization_tables iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check & Scope & Only & Parent & _).
assert(On:iteration_binding authorization_iteration=true)by(vm_compute;reflexivity).
destruct(binding_parent after_set_for gate iter _ iteration_binding _ ltac:(vm_compute;reflexivity) Parent Path On)as(h & Visit & Edge).
pose(P:=fun x:state 64 F=>authorization_tables x written second).
assert(Head:P h).
{ refine(observed_marked_heap after_set_for gate P (fun x y=>pair_same_data x y written second Order)
iteration_leaf auth_while (fun _=>false) authorizations_loop h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+ assert(In:List.In p(List.filter iteration_binding(subs after_set_for)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+ destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(pair_same_data x t written second Order(arithmetic_read_only_sound no_reads no_reads_sound p Pure x t r
(lreach_code _ _ _ _ (proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->auth_while p=true ->auth_while q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[auth_while];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(pair_same_data h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End Qz3081.

Module Qz3082.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import extra.
Import words.
Import Qz1dbb Qz1e5a Qz1dbd Qz1dbc Qz3ac Qz333 Qz1e71 Qz1e70 Qz1e8f Qz1e8c Qz1e85 Qz1bd2 Qz649 Qz1e6f Qzd52 Qze0 Qz144e Qz150 Qzcde Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qz9d Qz40 Qz67 Qz1e4f Qz8c2 Qzdee Qzf0d Qze98 Qz8c5 Qzd60 Qz8d8 Qz1c3 Qzefe Qz8c Qz184 Qz6a5 Qzd64 Qzddd Qzc0c Qz17ca Qzd62 Qz10d5 Qz15c5 Qz1321 Qz1e2d Qz1e53 Qz1e54 Qz6ad Qz876 Qz8f2 Qz6ac Qz1e58 Qz1e59 Qz1e4d Qz15b0 Qz1e9b Qz1e99 Qz16af Qz8b7 Qzd65 Qze97 Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23 Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52 Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06 Qz1d6b Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715 Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98 Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab Qz8a9 Qz1e90 Qz1d77 Qz1e91 Qz1e92 Qz1e93 Qz1e94 Qz1d8e Qz1e57 Qz1e95 Qz1e5b Qzcfc Qz3de Qzbcc Qz63 Qz1d8f Qz1d6e Qz1e96 Qz1e97 Qz1d76 Qz123d Qz1d4a Qz14b1 Qzfcf Qz1d6c Qz307e Qz307f Qz307d Qz3080 Qz3081 Qz1e4b Qz1e4a Qz1e98 Qz1e9a Qz1e9c Qz3079 Qz307a Qz307b Qz8b8 Qz1010 Qz150a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* The route from the writer inputs of set_delegation to the loop carry, for the
   ready form of the publication claim.  Each statement is the one of
   AuthorizationWarmWriter, AuthorizationPhysicalWriters,
   AuthorizationGateReaders, AuthorizationLoopCarry or ReceiptWriterExit with
   that claim replaced. *)
Local Opaque arithmetic_reader arithmetic_read_only invariant_check.
Definition ready_authorization_writer_inputs {F}:=ready_writer_inputs_with (@direct_mutation F)(@reached_code_catalog F)(@registered_query_body F).
Definition ready_physical_writer_inputs {F}:=ready_writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Lemma ready_gate_query_registration {F}(en gate:state 64 F) written second:
ready_authorization_writer_inputs en ->lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->loop_query_registration gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with calls_here _ ?f _=>
pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) Here ltac:(discriminate))as Source;
change(reached_account_query_layouts after_set_for gate site f xs written second)in Source;
exact(Source u b ls rt Path Ent)end.
Qed.
Theorem ready_warm_pair_writers {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->(forall key,List.In key root_constants ->global_word start key) ->(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->warm_registration en ->ready_authorization_writer_inputs en ->
forall gate written second,lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "htab_set" ->preserves_lexical_invocation after_set_for gate (fun t=>authorization_tables t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(remaining_writer_name f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Prefix) ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx & Ts & Pub & Get & Commit).
destruct(delegation_set_code_entry en u site xs b ls rt (path_code _ _ (proj1 Ms) _ _ Root)
(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Prefix)(lreach_reached _ _ _ _ Path)) Here Ent)
as(-> & ptr & n & Ptr & Len & _).
refine(ready_set_code_preserves_pair start _ t written second tx ptr n r Ms Base Full
(written_above_sponge start en gate written Ms Base Root Prefix W)ltac:(lia) Ts Ptr Len Pub _ Commit
(pair_same_data u _ written second ltac:(lia) eq_refl eq_refl eq_refl Pair) Run Good).
intros x V;exact(query_gate_layout start en gate x written second (strlit "get_account") _ Ms Base Root Constants Arena Prefix W
(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get & Commit).
pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Path) Ent)as Id.
change(b=function_body guestFn_increment_nonce)in Id;subst b.
refine(nonce_preserves_pair _ t written second r (path_mapped _ _ _ _ Ms Full)(eq_trans(path_base_address _ _ _ _ Full)Base)
ltac:(lia) (pair_same_data u _ written second ltac:(lia) eq_refl eq_refl eq_refl Pair) _ Commit Run Good).
intros x V;exact(query_gate_layout start en gate x written second (strlit "get_account") _ Ms Base Root Constants Arena Prefix W
(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(checked_query_pair _ gate written second 5 (path_mapped _ _ _ _ Ms At)
(eq_trans(path_base_address _ _ _ _ At)Base)ltac:(lia)
f site xs u b ls rt r t (checked_account_query f Q)(lreach_reached _ _ _ _ Path)
Here Ent _ Pair Run Good).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _))as ToB.
exact(query_gate_layout start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q
(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Path) Ent)
(Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as At.
exact(recovery_pair_invocation _ gate site xs written second (path_mapped _ _ _ _ Ms At)
(eq_trans(path_base_address _ _ _ _ At)Base)ltac:(lia) (recovery_cells_at_gate start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(code_pair_invocation after_set_for gate site xs written second
(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix)))ltac:(lia) Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Rows site u xs _ ls rt (lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path)) Here Enter)
as(h & child & warm & Heap & Limit & Ev & Slot & Ready & AwayRows).
assert(Eq:h=hp)by(change(heap_ptr_at u h)in Heap;unfold heap_ptr_at in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem ready_physical_writer_inputs_sound input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->ready_physical_writer_inputs en ->ready_authorization_writer_inputs en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached after_set_for gate b e ->query_row_inputs b e written second ->registered_query_body b e written second).
{ intros b e Visit (Setters & Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(initialized_code_rows input ctxt s0 k en gate written second _ v a d D Root Prefix W
(reached_trans _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach after_set_for gate site u ->Qz81.entry_call u f xs b ls rt ->
reached after_set_for gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _)). }
assert(Journal:forall p x,reached after_set_for gate p x ->initialized_journal_at x written).
{ intros p x At log J;exact(initialized_mutation_journal start en gate x written p log
(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D))
(Qz450.declaration_base _ _ _ D) Root Prefix W At J). }
cbv beta iota zeta delta [ready_physical_writer_inputs ready_authorization_writer_inputs ready_writer_inputs_with] in Raw |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(initialized_code_rows input ctxt s0 k en gate written second _ _ a d D Root Prefix W (Into _ _ _ _ Path Ent)
(Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;exact(Query _ _ (Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get & Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _ (reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
* pose proof(remaining_writer_name f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx & Ts & Pub & Get & Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)(reached_trans _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _ (reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem ready_gate_reader_writers input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->gate_reader_inputs en ->ready_gate_mutations en ->ready_physical_writer_inputs en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts & Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach after_set_for gate site u ->Qz81.entry_call u f xs b ls rt ->
reached after_set_for gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Here Ent _ _ (reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached after_set_for gate(bodyof name)e ->
query_row_inputs(bodyof name)e written second).
{ intros name e Ok At;apply(reader_inputs_supply_query input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia) At Ok);split.
- intros g u I Path;exact(Accounts g u I (reached_trans _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d (reached_trans _ _ _ _ _ _ At Path)). }
assert(C:code gate=guest_table)by exact(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Pre))).
cbv beta iota zeta delta [ready_gate_mutations ready_physical_writer_inputs ready_writer_inputs_with] in Mut |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d (Into _ _ _ _ Path Ent) H).
apply(group_data_frame u _ hp hp _ _ Pair (N.le_refl _) eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _ (lreach_code _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account (Into _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_ & Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At)).
* pose proof(remaining_writer_name f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx & Ts & Pub & _ & Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _ (Into _ _ _ _ Path Ent)At)).
Qed.
Theorem ready_loop_setter_facts {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->
warm_registration en ->ready_authorization_writer_inputs en ->
forall gate written second site s xs,
lreach deleg_body en after_set_for gate ->lreach after_set_for gate site s ->
pair_setter site=true ->calls_here site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
authorization_tables gate written second ->authorization_tables s written second /\
forall b ls rt tab key,Qz81.entry_call s(strlit "htab_set")xs b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "t")tab ->has_word s(strlit "authority")key ->
authorization_array_end s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>authorization_tables x written second).
assert(Codes:forall q args,calls_here q(strlit "get_code")args ->reached_code_catalog after_set_for gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q (strlit "get_code") args
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Call ltac:(discriminate)). }
pose proof(ready_gate_query_registration en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach after_set_for gate authorization_iteration iter ->P iter ->
(forall p,pair_leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase authorization_iteration iter P p) /\
(forall p f args,pair_callee f=true ->calls_here p f args ->preserves_lexical_invocation authorization_iteration iter P p f args)).
{ intros iter Iter Initial.
refine(pair_phrase_rules start iter authorization_iteration written second M
(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Iter))ltac:(lia) _).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(direct_setter_peer_end start gate q args written second M Base Gate Order W S Call
u b ls rt r t Full Pair Ent Run Good (fun tab key=>iteration_direct_order start en gate iter u ev written second q args b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(fee_entry f)eqn:Fee.
+ exact(proj1(fee_preserves_array_end en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix
ltac:(lia)(or_introl eq_refl) Fee u b ls rt r t Full Pair Ent Run)).
+ exact(ready_warm_pair_writers start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S
q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_ & _ & Only & _ & Inside & Check & Scope).
assert(Each:forall iter,lreach after_set_for gate authorization_iteration iter ->P iter).
{ intros iter Visit;apply(iteration_entry_pair gate iter written second Mg ltac:(lia) Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves & Calls).
exact(mapped_lexical_check authorization_iteration x P pair_leaf pair_callee
(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ At))
(fun x y _=>pair_same_data x y written second ltac:(lia)) Leaves Calls Check r t Initial Run Flow). }
destruct(lexical_enclosing_site iteration_binding pair_setter after_set_for gate s site Inside Path Mark)
as(body & iter & Bind & Visit & LocalPath).
assert(In:List.In body(List.filter iteration_binding(subs after_set_for)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves & Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(iteration_direct_order start en gate iter s ev written second site xs b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(observed_marked_heap authorization_iteration iter P (fun x y=>pair_same_data x y written second ltac:(lia))
pair_leaf pair_setter pair_callee site s (path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Visit))
Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem ready_loop_pair_carry {F}(start en:state 64 F) ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->
warm_registration en ->ready_authorization_writer_inputs en ->local_pair_carry en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(ready_loop_setter_facts start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs
gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma ready_writer_clock {F} root (start:state 64 F) lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(reached_return_time _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn [snd] in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma ready_writers_above_exit {F}(en:state 64 F) lower:
lower<=clock(snd(evaluate(deleg_body,en))) ->
ready_timed_delegation_sites lower en ->ready_timed_delegation_sites 0 en.
Proof.
intros End (R & Old & J0 & Dt & Wm).
pose proof(ready_writer_clock _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B (Time _ _ (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ A) B)) C).
- unfold ready_timed_gate_mutations in *.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(lreach_reached _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
pose proof(reached_trans _ _ _ _ _ _ G(lreach_reached _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by (apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _ (reached_trans _ _ _ _ _ _ Run X))).
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
pose proof(reached_trans _ _ _ _ _ _ G(lreach_reached _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by (eapply remaining_writer_name;eassumption).
rewrite Fun in Here.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
* intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T
(Time _ _ (reached_trans _ _ _ _ _ _ Run(reached_trans _ _ _ _ _ _ V X)))).
* intros x X _;exact(C x X(Time _ _ (reached_trans _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _ (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End Qz3082.

Module Qz3083.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.

Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.
Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d95 Qz1d72 Qz1d96 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz1d97 Qze3a Qz32b Qz31f Qz32a Qz17a Qz873 Qz8c Qze98 Qze96 Qz1d4a Qz1270 Qz123d Qz874 Qze97 Qz150a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz4a Qz896 Qz1f54 Qz1d30 Qzf0d Qz32b Qz1da Qz17c Qzdbc Qz5d5 Qz899 Qzdbd Qzd4 Qz2ea Qz81 Qze1 Qz1e Qz55 Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qzef Qz159 Qz50 Qz4f Qz23 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1fdb Qz8af Qz36d Qz31b Qz8b1 Qz3e4 Qzaaf.

Import Qz1fde.
Import Qz1fe1 Qz2d04 Qz1d54 Qz1ea3 Qz18b0 Qz4e8 Qz3d2 Qze34 Qz1c7 Qze50 Qz170e Qz170b Qzab0 Qz1010 Qz31e Qz1f54.

Import Qz450 Qz776 Qz3b7 Qz2d02 Qz1fe5 Qz1fe0 Qz771 Qz1fdd Qz4a6 Qz3ba Qzf7 Qz3b8 Qz897.
Import Qz3077 Qz1e99 Qz1e4c Qz1e4d Qz1e4a Qz1d57 Qzd52 Qz16af Qz1e4e Qze3 Qz1218 Qz1fe3 Qzd65 Qz8b7.

Import Qz3078 Qz1fe6 Qz1e98 Qz1e9a Qz1e9c Qz1ed1 Qz1d98 Qz1e2f Qz1d52.
Local Opaque evaluate guest_table guestAst.

Import Qz3079 Qz8b8 Qz1010 Qz150a.
Import panProps.
Import Lia.

(* A completed preparation pays for all of its descendants at the same cut. *)
Lemma writer_clock {F} root (start:state 64 F) lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(reached_return_time _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn [snd] in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End Qz3083.

Module Qz3084.
Import Qz150.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae.
Import Qzaaf Qz8b5 Qz8b1.
Import Qz1c4 Qz362 Qz544.

Import Qz906 Qzdc0 Qzaad.
Import Qze02 Qze01 Qzdc6.

Import Qzab0 Qz18b0 Qz876 Qzc14 Qz8b8 Qz8f Qze85.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma dispatch_suffix_tick {F}(en t:state 64 F)rv:
evaluate(dispatch_after_authorizations,en)=(Some(panSem.Return rv),t) ->
clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq dispatch_discard depth_exit),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite skip_before_eval;intro Run.
pose proof(returning_call_ticks _ _ _ _ _ _ Run)as NZ.
destruct(seq_return_after _ _ _ _ _ (fun s z w E=>no_return_sound(dispatch_discard,s)eq_refl _ _ E w eq_refl) Run)as(mid & Call & Rest).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & rt & v & u & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.

Lemma auth_without_return:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_exit_tick {F}(en fin entry:state 64 F)rv:
code en=guest_table ->evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) ->
reached depth_prepare en deleg_body entry ->
clock fin+1<=clock(snd(evaluate(deleg_body,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init End At)as(site & x & Call & R & Sub).
rewrite depth_message_origin in R,Run;rewrite skip_before_eval in Run.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(excluded_reach _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[discriminate Call|].
unfold depth_message_decl in E,Run;inversion E;subst.
destruct(finished_decl false _ _ _ _ _ _ _ Run)as(val1 & z1 & Read1 & Body1 & ->).
match goal with H:eval en _=Some _ |- _=>rewrite H in Read1;injection Read1 as <- end.
rewrite depth_environment_shape in Path,Body1.
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[discriminate Call|];inversion Step;subst.
destruct(finished_decl false _ _ _ _ _ _ _ Body1)as(val2 & z2 & Read2 & Body2 & ->).
match goal with H:eval (set_var _ _ _) _=Some _ |- _=>rewrite H in Read2;injection Read2 as <- end.
destruct(reach_first _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[discriminate Call|];inversion Step';subst.
+ destruct(seq_return_after _ _ _ _ _ (fun s z w E=>no_return_sound(depth_authorizations,s)auth_without_return _ _ E w eq_refl) Body2)as(after & Auth & Suffix).
pose proof(dispatch_suffix_tick _ _ _ Suffix)as Tick.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+ assert(Code:code v=guest_table)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(excluded_reach _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End Qz3084.

Module Qz3085.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz60c Qz479 Qz5f3 Qz365 Qz81 Qze1 Qz31e Qz477 Qz55 Qz5 Qz1010 Qz73 Qz473 Qz478.


Open Scope N_scope.
Import Qz1483 Qz18 Qz2ac Qze3 Qze50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.

Import Qz1715 Qz1d35 Qz1010 Qz60c Qz54 Qz55.
Local Opaque evaluate guest_table guestAst.
(* Where an invariant stands at a reached state.  The earlier checks carry an
   invariant through a completed phrase; these carry it to any state reached
   inside, with the clock taken at that state. *)
Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->launch_flow o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->calls_here a f xs ->Qz81.entry_call u f xs b ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->finish_or_error o ->cut<=clock t ->P call ->P t.

Lemma lexical_done p s o t:invariant_check phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->launch_flow o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Ms.
refine(mapped_lexical_check p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(reached_return_time _ _ _ _(lreach_reached _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(join_lexical_paths _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(join_lexical_paths _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia)
(Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p (s:state 64 F) q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;
repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition in_phrase q u:=exists a v,phrase a=true /\lreach root en a v /\cut<=clock v /\P v /\reached a v q u.
Definition in_callee q u:=exists a v f xs b ls rt,callee f=true /\lreach root en a v /\calls_here a f xs /\
Qz81.entry_call v f xs b ls rt /\let call:=set_locals ls(dec_clock v)in cut<=clock call /\P call /\reached b call q u.
Theorem lexical_site q u:invariant_check phrase callee root=true ->P en ->reached root en q u ->cut<=clock u ->
(lreach root en q u /\invariant_check phrase callee q=true /\P u) \/in_phrase q u \/in_callee q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex & Ok & Ps)|[(a & v & Hit & Lex & Cv & Pv & In)|(a & v & f & xs & b & ls & rt & Hit & Lex & Here & Enter & Cv & Pv & In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(child_cases _ _ _ _ Edge)as[Step|(f & xs & ls & rt & Here & Enter & ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[invariant_check]in Ok;rewrite Hit in Ok.
+ lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+ apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[invariant_check]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[invariant_check];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(entry_reached _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(mapped_preserved _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End Qz3085.

Module Qz3086.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz60c Qz479 Qz5f3 Qz365 Qz81 Qze1 Qz31e Qz477 Qz55 Qz5 Qz1010 Qz73 Qz473 Qz478.


Open Scope N_scope.
Import Qz1483 Qz18 Qz2ac Qze3 Qze50.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.

Import Qz1715 Qz1d35 Qz1010 Qz60c Qz54 Qz55.
Local Opaque evaluate guest_table guestAst.
Import Qz3085.
Local Opaque evaluate guest_table guestAst.
Import Qz1b3a.
Local Opaque evaluate guest_table guestAst.
(* What a state reached inside a phrase looks like, one constructor at a time. *)
Lemma inside_seq {F} p q (s:state 64 F) r u:reached(Seq p q)s r u ->
r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma inside_if {F} g p q (s:state 64 F) r u:reached(If g p q)s r u ->
r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0 /\reached p s r u) \/(w=n2w 0 /\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma inside_dec {F} x sh e p (s:state 64 F) r u:reached(Dec x sh e p)s r u ->
r=Dec x sh e p \/exists val,eval s e=Some val /\sh=shape_of val /\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma inside_bind {F} key sh f args tail (s:state 64 F) r u:reached(DecCall key sh f args tail)s r u ->
r=DecCall key sh f args tail \/exists b ls rt,Qz81.entry_call s f args b ls rt /\
(reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\shape_of val=rt /\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma inside_call {F} dst f args (s:state 64 F) r u:reached(Call(Some(dst,None))f args)s r u ->
r=Call(Some(dst,None))f args \/exists b ls rt,Qz81.entry_call s f args b ls rt /\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma inside_assign {F} k x e (s:state 64 F) r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma inside_skip {F} (s:state 64 F) r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma inside_return {F} e (s:state 64 F) r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
End Qz3086.

Module Qz3087.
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
Import SourceSemantics Parameters.
Import Qz8c Qz184 Qz158 Qz680 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz67e Qz150 Qz1 Qzd4 Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e Qz3086 Qzd6a Qz1ed2 Qz123d Qz150a Qz318 Qz1d57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* With an empty transaction storage table destroy_storage returns right after
   its lookup, so no write to a table is reached inside it. *)
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Definition destroy_write(q:prog 64):bool:=destruction_mark_setter q ||
(bool_decide(List.length(ep_subs q)=List.length(ep_subs(journal_root true))) &&bool_decide(ep_callees q=ep_callees(journal_root true))).
Definition destroy_lookup:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_after:=match destroy_lookup with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match destroy_after with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match destroy_after with Seq _ p=>p|_=>panLang.Skip end.
Definition lookup_members:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(ep_bodyof f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))lookup_members.
Lemma lookup_excludes:forallb(excluded_entry destroy_write in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))destroy_lookup.
Proof. reflexivity. Qed.
Example lookup_shape:destroy_lookup=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_after.
Proof. reflexivity. Qed.
Example after_shape:destroy_after=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(destroy_write q))[destroy;destroy_lookup;destroy_after;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.

change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem empty_destroy_quiet {F}(s:state 64 F)q u:mapped s ->empty_transaction_storage s ->reached destroy s q u ->destroy_write q=true ->False.
Proof.
intros M(ts & tab & Ts & (Dom & Stored) & Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1 & P2 & P3 & P4 & P5 & P6 & _).
rewrite destroy_shape in At;destruct(inside_dec _ _ _ _ _ _ _ At)as[Eq|(v & LoadedValue & _ & In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One (ts+(n2w 32+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold gas_cell in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
rewrite lookup_shape in In;destruct(inside_bind _ _ _ _ _ _ _ _ In)as[Eq|(pc & ls & rt & Enter & In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=guest_table)by exact(proj1 M).
destruct In1 as[In1|(old & z & Get & _ & _ & In1)].
{ pose proof(excluded_reach destroy_write in_lookup lookup_excludes pc(set_locals ls(dec_clock entry))q u C
(excluded_body destroy_write in_lookup lookup_excludes entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0 & -> & V0 & K0).
destruct(checked_scalar_call_argument entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1 & _ & _ & K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply bind_same).
rewrite T in V0;injection V0 as <-.
pose proof(empty_get_returns_value(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in *.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite after_shape in In1;destruct(inside_seq _ _ _ _ _ In1)as[Eq|[In2|(m & Run & _)]].
- rewrite<-after_shape in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(inside_if _ _ _ _ _ _ In2)as[Eq|(w & _ & [(_ & In3)|(_ & In3)])].
+ rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+ rewrite(inside_return _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+ rewrite(inside_skip _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:destroy_write(journal_root true)=true.
Proof. vm_compute;reflexivity. Qed.
(* The two consumers of the old registered_destroy_entry. *)
Theorem empty_destroy_no_delete {F}(s u:state 64 F):mapped s ->empty_transaction_storage s ->reached destroy s(journal_root true)u ->False.
Proof. intros M E At;exact(empty_destroy_quiet s _ u M E At delete_is_a_write). Qed.
Theorem empty_destroy_no_mark {F}(s u:state 64 F)site:mapped s ->empty_transaction_storage s ->reached destroy s site u ->destruction_mark_setter site=true ->False.
Proof. intros M E At K;refine(empty_destroy_quiet s site u M E At _);unfold destroy_write;rewrite K;reflexivity. Qed.
End Qz3087.

Module Qz3088.
Import Qz307b Qz3082.
Import Qzd6a Qz3087.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e9a Qz1d98 Qz1e98 Qz1d72 Qz1d71 Qz1ea3 Qz1d6c Qz1d54 Qz1ed2 Qz8c Qz1ed1 Qz1ea4 Qz1e51 Qz1d65 Qz1d69 Qz1d68 Qz1d64 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz81 Qz31e Qze1 Qz1e Qzf0d Qzd52 Qz18 Qz3 Qz5 Qze3 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ed5.
Import Qz1ed6.
Definition empty_authorization_source_rows {F}(en:state 64 F):=
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) /\
warm_registration en /\ready_physical_writer_inputs en /\
(external_setter_rows en (fun _=>True) \/
code_mark_registration en /\external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qz625 Qz450 Qz23 Qzcfc Qzbcc Qz63.
Theorem empty_authorization_source_rows_sound input ctxt s0 k en ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
(forall v,reached deleg_body en decode_call v ->guest_arenas v) ->authorization_recipient_seed en ->empty_authorization_source_rows en ->authorization_table_inputs en.
Proof.
intros D start Root Active Low Room Arena Seed (Journal & Destroy & Warm & Nonfee & Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(initialized_recipient_key input ctxt s0 k en D Root Seed)as Keys.
pose proof(ready_loop_pair_carry start en ev Active Low Room M (declaration_base _ _ _ D) Root
(declared_workspace_zero _ _ D)(Qzcfc.installed_root_constants _ _ _ _ D) Arena Warm (ready_physical_writer_inputs_sound input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+ destruct(delegated_destroy_origin en u (proj1 Me)At)as(writer & Prior & Path).
exfalso;exact(empty_destroy_no_delete writer u (path_mapped _ _ _ _ Me Prior)(Destroy writer Prior) Path).
+ destruct(Journal u At)as(bs & tx & msg & fence & first & owns & log & Rows & Own & G).
exact(delegated_jset_layout en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[gas_load(strlit "ev")168;k;v]))as[(k1 & v & ->)|Cold].
{ exact(registered_warm_setter start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[gas_load(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key & value & ->);destruct Insert as[Legacy|(Rows & _)].
- apply(remaining_setter_rows en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+ destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+ discriminate.
+ discriminate.
+ exact Logic.I.
- exact(registered_code_mark input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(remaining_setter_rows en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic (x=gas_load(strlit "ts")24))as[->|Other].
+ assert(Mark:destruction_mark_setter site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(delegated_destroy_site destruction_mark_setter en s site (proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me) Visit Mark)as(w & Hit & Path).
exfalso;exact(empty_destroy_no_mark w s site (path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (Qz1010.lreach_reached _ _ _ _ Path) Mark).
+ destruct(pair_setter site)eqn:Pair.
2:{ assert(ColdRow:x<>gas_load(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_ & Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(pair_setter_name site x key value H Pair)as LocalArg.
destruct LocalArg as(name & -> & N);exact(local_authorization_rows input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.

Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e9a Qz1d98 Qz1e98 Qz1d72 Qz1d71 Qz1ea3 Qz1d6c Qz1d54 Qz1ed2 Qz8c Qz1ed1 Qz1ea4 Qz1e51 Qz1d65 Qz1d69 Qz1d68 Qz1d64 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz81 Qze1 Qz1e Qzf0d Qzd52 Qz18 Qz3 Qz5 Qze3 Qz2ac.
Import Qz1ed5.
Import Qz1e4d Qz1ed6 Qz1d66 Qz15b0 Qz159 Qz31e Qz1010 Qz1218 Qz123d Qz101e.
Import Qz1ed7.
Theorem empty_delegation_reader_rows {F}(en:state 64 F):
code en=guest_table ->
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) ->
warm_registration en ->ready_physical_writer_inputs en ->code_mark_registration en ->account_mark_registration en ->empty_authorization_source_rows en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(account_entries_supply_rows en C Account))))))).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e4e Qz1e9c Qz1e99 Qz1e4c Qz1e2f Qz1ed7 Qz1ed5 Qz1d52 Qzab0 Qz1e4d Qz1e4a Qz1e9b Qzd65 Qzdef Qz8b7 Qzf0d Qz1e Qze1 Qz81 Qz1010 Qz1218 Qz3 Qz5 Qz1 Qz101e Qz8f2 Qz31e.
Import Qz1ed6 Qz1ed2 Qz1ed1 Qz1d98 Qz1d57 Qzd52 Qz16af Qz1d64 Qz1d66 Qz1d72 Qz23 Qz18 Qze3.
Import finite_map.
Import Qz3078.
Theorem empty_delegation_catalog_rows input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->reader_catalogs en ->ready_gate_mutations en ->
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->empty_transaction_storage writer) ->
warm_registration en ->empty_authorization_source_rows en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as C.
destruct(reader_catalog_registrations en C Cats)as(Reads & Accounts & Codes).
exact(empty_delegation_reader_rows en C Journal Destroy Warm
(ready_gate_reader_writers input ctxt s0 k en D Root Reads Mut) Codes Accounts).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f55 Qzaaf Qz17c Qz3e4 Qz8b1 Qz55 Qzde Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qz150a Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz18b1 Qz1f54 Qz60f Qz4e8 Qzd04 Qzcf8 Qzcf9 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Import Qz1fe6.
Definition empty_depth_authorizations {F}(en:state 64 F):=forall ev msg te count,
active_child en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached depth_prepare en deleg_body entry ->depth_recipient_words en msg /\empty_authorization_source_rows entry.

Theorem empty_local_delegation_frame input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
empty_depth_authorizations en ->reached Qz1e.entry_call start depth_prepare en ->
reached depth_prepare en deleg_body entry ->guest_arenas en ->active_child en ev ->scratchStart<=w2n ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->table_writes_separate deleg_body entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low (proj1 Cells) Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(depth_recipient_seed en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(authorization_table_inputs_sound input ctxt s0 k entry D At
(empty_authorization_source_rows_sound input ctxt s0 k entry ev D At Active Low (proj1 Cells)
(fun v V=>depth_observed_arenas start en v decode_call M (declaration_base _ _ _ D)Depth Arena
(reached_trans _ _ _ _ _ _ Deleg V)eq_refl) Seed Inputs))as Tables.
apply(delegation_nonhash_footprint input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(delegation_cases f Class)as[->|[->|Other]].
- exact(heap_table_constructor_writes start u q xs b ls rt addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit) Here Enter High).
- exact(delegation_nibble_writes input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(authorization_writer_sound input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(layout_writer_sites entry (path_code _ _ (proj1 M) _ _ At) Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End Qz3088.

Module Qz3089.
Import Qz307b Qz3082.
Import Qz3088.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f54 Qz1f55 Qzaaf Qz17c Qz3e4 Qz8b1 Qz55 Qzde Qz4e8 Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qzd04 Qz150a Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz18b1 Qz1f54 Qz60f Qz4e8 Qzd04 Qzcf8 Qzcf9 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Import Qz1fe6 Qz3083 Qz3084 Qz3079 Qz8b8 Qz3078.
Open Scope N_scope.
Definition return_authorizations {F}(start:state 64 F)lower:=forall prep en,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
empty_depth_authorizations en.

Theorem catalog_return_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->return_authorizations start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same (rv & fin & Result & Cut) ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(delegation_exit_tick en fin entry rv
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Step)) Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(ready_timed_at_zero entry(ready_writers_above_exit entry (lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(empty_delegation_catalog_rows input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ At ToEntry) Cat Gate J Dt W). }
exact(prepared_positive_recipient input ctxt s0 k prep en lower ev msg te count D U P
(catalog_open_recipients start (lower+1) M (declaration_base _ _ _ D) U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End Qz3089.

Module Qz308a.
Import Qz307b Qz3082.
Import Qz3088.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f54 Qz1f55 Qzaaf Qz17c Qz3e4 Qz8b1 Qz55 Qzde Qz4e8 Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qzd04 Qz150a Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz18b1 Qz1f54 Qz60f Qz4e8 Qzd04 Qzcf8 Qzcf9 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Import Qz1fe6 Qz3083 Qz3079 Qz8b8 Qz3078.
Open Scope N_scope.
Definition exited_authorizations {F}(start:state 64 F)lower:=forall prep en,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
lower+1<=clock(snd(evaluate(preparation,prep))) ->empty_depth_authorizations en.

Theorem catalog_exited_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->exited_authorizations start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(reached_return_time _ _ _ _ ToEntry)as Bound.
destruct(ready_timed_at_zero entry(ready_writers_above_exit entry (lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(empty_delegation_catalog_rows input ctxt s0 k entry D (reached_trans _ _ _ _ _ _ At ToEntry) Cat Gate J Dt W). }
exact(prepared_positive_recipient input ctxt s0 k prep en lower ev msg te count D U P
(catalog_open_recipients start (lower+1) M (declaration_base _ _ _ D) U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End Qz308a.

Module Qz308b.
Import Qz307b Qz3082.
Import Qz31b.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f54 Qz1f55 Qzaaf Qz17c Qz3e4 Qz8b1 Qz55 Qzde Qz4e8 Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qzd04 Qz150a Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz18b1 Qz1f54 Qz60f Qz4e8 Qzd04 Qzcf8 Qzcf9 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Import Qz1fe6 Qz3083 Qz3084 Qz3079 Qz8b8 Qz3078.
Open Scope N_scope.
Import Qz3089 Qz308a.
(* A return of the depth helper suffices for individual fields. For caught
   exceptions the whole preparation has to complete before the snapshot. *)
Definition completed_authorizations {F}(start:state 64 F) lower:=
exited_authorizations start lower /\return_authorizations start lower.

Lemma completed_authorizations_up {F}(start:state 64 F) low high:
low<=high ->completed_authorizations start low ->completed_authorizations start high.
Proof.
intros Le (Exit & Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia) Step Same ltac:(lia)).
- intros prep en At Time Step Same (rv & fin & Done & Last).
exact(Ret prep en At ltac:(lia) Step Same (ex_intro _ rv(ex_intro _ fin(conj Done (N.le_trans _ _ _ Le Last))))).
Qed.
Theorem catalog_completed_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
ready_timed_writer_sites start(lower+1) ->completed_authorizations start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(catalog_exited_authorizations input ctxt s0 k lower D U P Cat Create Sites)
(catalog_return_authorizations input ctxt s0 k lower D U P Cat Create Sites)).
Qed.

(* Beyond the initial clock no preparation can satisfy the entry cut. *)
Theorem guarded_completed_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
invocation_warming_catalogs start(lower+1) ->creation_authorization_environment start(lower+1) ->
(lower<=clock start ->ready_timed_writer_sites start(lower+1)) ->completed_authorizations start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower (clock start))as[InRange|Past].
- exact(catalog_completed_authorizations input ctxt s0 k lower D U P Cat Create (Sites InRange)).
- split;intros prep en At Time;pose proof(path_clock_bound _ _ _ _ At);lia.
Qed.
End Qz308b.

Module Qz308c.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz1e Qz81 Qze1 Qz621 Qz31e Qz55 Qzdf3 Qzf1b Qz874 Qze6a Qz18b3 Qz473 Qz8b8 Qz150a Qz18 Qz5d5.
Local Open Scope N_scope.
Local Opaque evaluate.

(* The tables of the setter calls made at clock [c] or above, inside a dispatch preparation that finishes.
   [c] is the cut of the release and pair facts: a preparation that ends at [c-1] calls its setters at [c] or above. *)
Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=
forall en r fin,reached Qz1e.entry_call start dispatch_body en ->
evaluate(dispatch_body,en)=(r,fin) ->finish_or_error r ->c<=clock fin+1 ->
forall site s xs b ls rt,reached dispatch_body en site s ->calls_here site(strlit "htab_set")xs ->
Qz81.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->
forall field h tab key,field_table_entry(set_locals ls(dec_clock s))field h tab key ->
bounded_setter_table(set_locals ls(dec_clock s))tab \/reusable_setter_table(set_locals ls(dec_clock s))tab.

(* The same at every cut where the releases and pairs are known. *)
Definition setter_tables_at_cuts {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->setter_tables_from start(lower+1).

Lemma setter_tables_up {F}(start:state 64 F) c d:
c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia) site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.

Lemma setter_tables_next {F}(start:state 64 F) c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c (c+1) ltac:(lia)). Qed.

Lemma setter_tables_untimed {F}(start:state 64 F) c:
reached_dispatch_setter_tables start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
(* For the old packages, which still have the tables at every setter call. *)
Coercion setter_tables_untimed:reached_dispatch_setter_tables >-> setter_tables_from.

Lemma finished_inside {F} root(en fin s z:state 64 F) r q p:
evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.

Lemma last_inside {F} root(en s z:state 64 F) q p:
reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.

Lemma exit_inside {F} root(en fin s:state 64 F) r p:
evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.

(* A call inside a run is made at least one tick above the end of the run. *)
Lemma call_above_exit {F} root(en fin s:state 64 F) r site f xs b ls rt:
evaluate(root,en)=(r,fin) ->reached root en site s ->calls_here site f xs ->
Qz81.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(finished_inside _ _ _ _ _ _ _ _ Run (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter) E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs & _ & _ & Tick);lia.
Qed.

Lemma timed_setter_frames {F}(start en fin:state 64 F) r c addr:
setter_tables_from start c ->reached Qz1e.entry_call start dispatch_body en ->
evaluate(dispatch_body,en)=(r,fin) ->finish_or_error r ->c<=clock fin+1 ->
reusable_dispatch_setters en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia) field h tab key Fields).
Qed.
End Qz308c.

Module Qz308d.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2ac Qz4a Qz150a Qz1fd9 Qz1bd8.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz60f Qz63.
Import Qz4cb Qz2bc Qz491 Qz48f Qz48e.
Import Qzd0e Qz1fd9 Qz1bd8 Qz89d Qz18b3 Qzf1b.
Import Qz1fe6.
Definition root_actions_at {F}(start en:state 64 F):=forall ev rec msg,
reached Qz1e.entry_call start depth_prepare en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->gas_cell en ev 112=panSem.Word msg ->guest_arenas en ->depth_tag_actions en ev rec.
End Qz308d.

Module Qz308e.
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
Import Qz1f0a Qz1c09 Qz1c13 Qz21ab Qz218c Qz26ec Qz2151 Qz8b7 Qz156b Qz184e Qz1f4a Qzd52 Qzed2 Qz22f1 Qz3067 Qz306c Qz3068 Qz306a Qz1981 Qzf0d Qz670 Qzc08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze packet locations at dispatch. Operand-stack writes need only
   preserve heap data until we reidentify the chain on return. *)
Definition store_bundle {F}(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb (X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X /\
exists item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(forall b len,X b len ->forall c k,instance_segments item c k ->segment_apart b len c k) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
(forall q,List.In q inner ->apart_from(fun b len=>X b len \/cache_regions ws item b len)q).

Theorem store_bundle_entry (s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,packet_allocations s p b len ->owns b len /\w2n msg+176<=w2n b) ->
reserved_chain s bs tx msg fence first frames ->w2n bs<=w2n log ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions s frames).
Proof.
intros builder ((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
(owns & Own & Full) Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>(exists p r,List.In(p,r)frames /\packet_allocations s p b len) \/cache_regions ws item b len).
assert(Clear:forall q,List.In q inner ->apart_from X q).
{ intros q I.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ exact(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size (or_introl(conj Res W)) Seg). }
destruct(N.lt_ge_cases lo (w2n b+len))as[Large|Small].
- apply(Apart hp q (proj1 Lay) Rq (Reg q I) b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(cache_slot_below_block s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _ (Reg q I))as Min.
pose proof(proj1(inner_segment_span s hp q d size Rq Seg));lia. }
assert(Base:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low (Floor p RegP))]. }
split.
- refine(runtime_subset s bs tx msg fence first _ _ Own _).
intros b len (p & r & I & Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len (p & r & I & Rel) c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+ exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+ right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem store_bundle_exit (t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->X b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros (RT & item & address & next & (Placed & Prefix) & Gaps & Loc & High & (nextP & (rn & Data) & Floor) & Saved) Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(cache_owns t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len (Back p r I b len Rel) c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first next q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_ & p & v & Hit & Rel)|(Above & w & it & Now & Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End Qz308e.

Module Qz308f.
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
Import Qz1ef9 Qz1f0a Qz1c09 Qz10d5 Qz8b7 Qzd4 Qz17c Qz138d Qz1b4 Qz3d1 Qz32a Qz6ad Qz152b Qz876 Qze1 Qz81 Qz11c8 Qz248c Qz306b Qz306a Qz308e Qz138e Qz5 Qz670 Qz1e Qz8f2 Qz11c0.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_setup:
before_cut tail_marker invokes_dispatch before_driver_init frame_loop=false.
Proof. vm_compute;reflexivity. Qed.

Lemma loop_cache_workspace input ctxt s0 k sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_loop sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
witness_cache_after_workspaces start ws /\exists kb,
FLOOKUP(globals sys)evm_key_name=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ sys Cs (proj2 ws_pointer_after_init) From))in Ws.
split.
2:{ destruct(key_before_world_at_tail input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
exists key;split;[|rewrite Other in Ws;injection Ws as <-;exact Room].
rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ sys Cs eq_refl From));exact Named. }
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.

Local Opaque guestAst guest_table.

Theorem pop_storage_seed input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start frame_loop x ->
current_chain x child rec frames ->w2n bs<=w2n log ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
exists ws kb,witness_cache_after_workspaces start ws /\
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb (chain_regions x ((child,rec)::frames)).
Proof.
intros D start builder Site C Before (Full & Floor & Own & Order & Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws & item & Loc & Placed & Cache & Group).
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(loop_cache_workspace input ctxt s0 k x ws D Site Name)as(Work & kb & Key & PW).
pose proof(block_key_above_record bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child0 & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,cache_regions ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b)).
{ intros b len [(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(store_bundle_entry x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _
(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Floor Own))child rec frames C) Before _).
- destruct Own as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(cache_owned_return x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
Qed.
End Qz308f.

Module Qz3090.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2f01 Qz2ef1 Qz207e BBCopy Qz2078 Qz2069 Qz2008 Qz1f4d Qz450 Qz188a Qz23 Qz2ef3 Qz18 Qz5d5 Qz2fa4 Qz2f7a Qz2fa3 Qz5 Qz2f7e Qz1e Qz2ee8 Qz2ef0 Qz2f0a Qz2f0b Qz2f1c Qz2f20 Qz2e98 Qz2e9a Qz2eb3 Qz2ed7 Qz2ee4 Qz2ee5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Lemma payment_dispatch8 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
published_launches start lower ->memory_outside_range start lower ->bb_disp_res8 start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(payment_light_writer a(w2n op)))as[Light|Heavy].
{ apply(disp_observed_lift _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(payment_light_watch input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W
pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold payment_light_writer.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(account_cases (dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold unhandled_bytes in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x))).
{ intros([E|I] & C);[apply Heavy;unfold payment_light_writer;assert(Ca:copy_ready a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;left;exact I.
+ intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;right;exact I.
+ intro C;apply Heavy;assert(Ca:copy_ready a)by exact C;unfold payment_light_writer;tauto.
- exfalso;apply Heavy;unfold payment_light_writer;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(classic(banked_buffer_head start y))as[Done|Missing];[exact Done|].
refine(published_buffer_bank _ x a y lower M (Qz450.declaration_base _ _ _ D) U P Cut Site eq_refl _ _ Bx _).
+ rewrite Body,Ey;exact(N.le_refl _).
+ pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+ intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I
ev rec tail root stack Chain (executing_stack_data x a ev rec eq_refl Current) Nest Buf)as[Keep|(Pub & _)].
* exfalso;apply Missing;apply(disp_observed_lift _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0 & R0 & _) & _);pose proof Ex as((V & R & _) & _).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
* rewrite Ey;exact Pub.
Qed.

Import Qz2f79.
Lemma payment_dispatch4 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->
selected_transfer_targets start lower ->all_creation103 start lower ->memory_outside_range start lower ->
bb_disp_res4 start lower /\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(payment_launches input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(payment_dispatch8 input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(selected_from_head_fields input ctxt s0 k lower D M U P Warm(nonlaunch_creation _ _ Cr))as Fields.
pose proof(selections_of_index _ _ M(selections_of_warm input ctxt s0 k lower D M U P
(selected_before_warm _ _ M Fields)))as W4.
pose proof(lookup_call_part _ _(lookup_account_part _ _ _ Core))as B1.
pose proof(selected_transfer_legacy _ _ Paid)as G2.
split.
{ exact(priced_read_dispatch input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ B1)) Warm
(selected_cc input ctxt s0 k lower D U P B1 Warm G2
(selected_call input ctxt s0 k lower D U P B1 Warm G2
(creation_residuals13 input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold launch_bytes in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(priced_read_dispatch_watch input ctxt s0 k lower D U P (priced_handles _ _ (core_handles _ _ B1)) Warm
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(selected_cc_watch input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(selected_call_watch input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(creation_residuals13_watch input ctxt s0 k lower D U P Warm W4
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End Qz3090.

Module Qz3091.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz3 Qz20cc Qz20d0.
Import Qz20cb.
Import Qz209f Qz2097.
Import Qz2093.
Import Qz1.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz18 Qz1da Qz81 Qz1b4.
Import Qz1b3.
Import Parameters.
Import SourceSemantics.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz63 Qz5f7 Qz189a Qze3.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz8b1 Qz188a Qz1895 Qz3c9 Qzd4 Qz1a9 Qz4a Qz54 Qz2ac.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qzfb0 Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz23 Qz450 Qz18 Qz5d5 Qz1f4e Qz1f4d BBCopy.
Import Qz2097 Qz20cb Qz2093 Qz2092 Qz20f8.
Import SourceSemantics Parameters.
Import Qz2f1c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The only gas and alignment facts the range descent still consumes. Each
   debit may use the meter on every strictly earlier driver state. *)
Definition range_debits (start:state 64 HostMemory.HostMemory) lower:=
forall head x y,reached Qz1e.entry_call start driver head ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->past_meter head (clock y) ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
funded_pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.




Definition range_blocks (start:state 64 HostMemory.HostMemory) lower:=
forall head x,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->lower<clock x ->local_block x.

(* Bank preservation at a cut may use the memory premise at that same cut. *)



Lemma past_meter_later (head:state 64 HostMemory.HostMemory) low high:
low<=high ->past_meter head low ->past_meter head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.

Theorem range_meter input ctxt s0 k lower cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=cut ->range_debits start lower ->range_blocks start lower ->
forall head,reached Qz1e.entry_call start driver head ->
metered_head(Qz2e5.initial_frames head) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->banked_buffer_head start x) ->
past_meter head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head y
(Qzf46.prefix_next head x y Past On Run)));lia.
- pose proof(meter_past head (c+1) Seed (IH (c+1) ltac:(lia) ltac:(lia)))as Prev.
refine(local_meter_sound start head lower c M (declaration_base _ _ _ D) Root U P ltac:(lia)
(fun x Past On Time=>Banks x Past On ltac:(lia)) _).
refine(writer_meter_sound input ctxt s0 k head c D M Root
(fun x Past On Time=>Blocks head x Root Past On ltac:(lia)) _).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia)
(past_meter_later head (c+1) (clock y) ltac:(lia) Prev) Bank Arena base credit Meter Cap j Work Pending). }
exact(meter_past head cut Seed (Go (clock head) cut ltac:(lia) (N.le_refl _))).
Qed.

(* At a metered head every copy or log dispatch is in range, so the premise
   for out-of-range dispatches follows by descending on the clock cut. *)
End Qz3091.

Module Qz3092.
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
Import Qz1ef9 Qz1f0a Qz1c09 Qz10d5 Qz8b7 Qzd4 Qz17c Qz138d Qz1b4 Qz3d1 Qz32a Qz6ad Qz152b Qz876 Qze1 Qz81 Qz11c8 Qz248c Qz306b Qz306a Qz308e Qz138e Qz5 Qz670 Qz1e Qz8f2 Qz11c0.
Import Qz8f3 Qz2097 Qz1da Qzf46 Qzf Qz2e5 Qz8eb Qz4f Qz308f Qz18 Qze3 Qz8ec Qz6a3 Qz1f4e.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_block_setup:
before_cut tail_marker invokes_dispatch before_driver_init frame_loop=false.
Proof. vm_compute;reflexivity. Qed.

(* The block record is allocated by state_init and its pointer is fixed
   afterwards, so its room below the heap limit holds at every loop head. *)
Theorem initialized_loop_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_loop s ->local_block s.
Proof.
intros D start Root.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & _ & Hi & bs & tab & B & _ & _ & Gap & End & _).
exists bs;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B.
- change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Qz3092.

Module Qz3093.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qz60b Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz60f Qz189a Qz771 Qz36e Qz49f Qz329 Qz328 Qze6f Qz173 Qz4a Qz8c Qz18 Qz2c2 Qz3d2 Qze34 Qz2ac Qz32b Qz50 Qz51.
Import Qz18ae Qz18b3 Qz127b Qz198d Qz12c1 Qz18a3 Qz18a4 Qz2 Qz186f Qz31e Qz618 Qz2b42 Qz6f8 ProtectedGlobal Qz2b5 Qz3b8 Qzc Qz10 Qz36d.
Import lemmas.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qzd4 Qz5 Qz3 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.
Import Qz6f5 Qz4ab Qzabb Qz1a9 Qz1d5 Qzaba.
Import Qz18a5 Qz36d Qzc Qz10 Qz4e8 Qz8b4 Qze63 Qz473 Qz3df Qz55 Qzd78 Qz8f Qz49f Qz3dc Qzf2 Qz186f.
Import Qz18ac Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz31e Qz479 Qz165f.
Import Qz18ae Qz18b3 Qz127b Qz3e3 Qz195d Qze5c Qz3c9.
Import Qz198e Qz12d3 Qzfb0 Qz12c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition empty_length {F}(s:state 64 F) ev:=gas_cell s ev 32=panSem.Word(n2w 0).
Lemma empty_length_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->empty_length s ev ->empty_length t ev.
Proof. intros E L;unfold empty_length,gas_cell in *;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma empty_length_cell {F}(s t:state 64 F) ev:(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) ->
empty_length s ev ->empty_length t ev.
Proof. intros K L;unfold empty_length;rewrite K by(unfold buffer_offset;auto);exact L. Qed.



Lemma quiet_empty_length {F}(s t:state 64 F)child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->empty_length s child ->empty_length t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(quiet_start_table_words s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold empty_length,gas_cell in *;rewrite Fields by auto;exact P.
Qed.

(* Every driver opens with an empty EVM memory. *)
End Qz3093.

Module Qz3094.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz18 Qz5 Qz81 Qz19a4 Qz870 Qz621 Qz620 Qz61a Qz49c Qz3e2 Qz4a Qz3e4 Qze77 Qz51 Qz50 Qz477 Qz479 Qz8b1 Qz8c Qz3d2 Qzde ProtectedGlobal Qz17c Qzd4 Qz1 Qz2ac Qzf40 Qz2c2 Qz17a Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatch_body.
Lemma preparation_funding_cell {F}(en:state 64 F) ev rec a:
separated_records ev rec [] ->scratchStart<=w2n rec ->
List.In a(root_funding_words ev rec) ->
scratchStart<=w2n a /\forall i,List.In i [48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros ((Floor & Roof & Align) & Gap & Tail) Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i [<-|[<-|[<-|[]]]] E;apply(f_equal w2n)in E;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem dispatch_direct_funding {F}(en:state 64 F) ev rec msg cap:
mapped en ->separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->
forall q,direct_dispatch_store q=true ->preserves_phrase dispatch_body en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn [direct_dispatch_store]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
destruct(store_effect _ _ s t Run)as(dst & v & m & Dest & V & _).
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl.
apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(preparation_funding_cell en ev rec a Geo Low InA)as(Floor & Apart).
unfold dispatch_direct in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as(w & ->).
apply(proj2(proj2(stored_word s t _ _ dst w Dest V Run))).
exact(proj1(dispatch_message_store_separate en s ev msg a _ _ dst (ValWord w) C Ev
(scalar_frame_access en ev 112 M (proj1 Geo) ltac:(lia) eq_refl) Link Ext Floor At Msg Dest V)).
- destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body
FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad) At Frm v V)as(w & ->).
apply(proj2(proj2(stored_word s t _ _ dst w Dest V Run))).
destruct(dispatch_frame_offset _ _ Frm)as(i & Inside & Da);rewrite Da in Dest.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s (gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(gas_address_eval s _ ev i (eq_trans Same Ev))in Dest;injection Dest as <-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End Qz3094.

Module Qz3095.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz17c Qz60f Qzd0b Qz36d Qz6b4 Qz36e Qze1 Qzd08 Qz31e Qz81 Qz5 Qz1e.

Open Scope N_scope.
Local Definition current_record:=strlit "cur_cont".
Local Definition depth_record_calls:=enabled(checked_keys current_record).

Local Example depth_record_frame_checked:
forallb(entry_ok current_record depth_record_calls)(functions guestAst)=true /\
keeps_key current_record depth_record_calls depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem depth_jumpdest_record_order {F}(start entry caller:state 64 F)site args:
code start=guest_table ->
reached Qz1e.entry_call start depth_prepare entry ->
reached depth_prepare entry site caller ->calls_here site(strlit "compute_jumpdests")args ->
ordered_record_globals(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(path_code _ _ Code _ _ At)as EntryCode.
destruct(reached_depth_record_order start entry Code At)as(_ & rec & Current & Cap).
destruct depth_record_frame_checked as(Table & Body).
pose proof(proj2(reached_keeps_key current_record depth_record_calls Table depth_prepare entry _ _
EntryCode Body LocalVisit))as Same.
assert(Observe:depth_observer site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold current_record in Same.
exists rec;split;[now rewrite Same|].
exact(depth_reached_order entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End Qz3095.

Module Qz3096.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Qz3095 Qz2bc Qzd06 Qz4cb Qz491 Qz48f Qz48e Qz4a Qzde Qz74 Qz3d1 Qz49c Qz3e2 Qz18 Qz3d2 Qz81 Qz5 Qz54 Qz2ac Qz1e Qz36d Qz621 Qze3 Qz31e Qz479 Qz6b4 Qz60f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem depth_bitmap_preserves_credit {F}(start depth en:state 64 F) ev rec cap:
mapped start ->reached Qz1e.entry_call start depth_prepare depth ->
reached depth_prepare depth dispatch_body en ->separated_records ev rec [] ->
forall site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Depth Visit))as Ms.
destruct(depth_jumpdest_record_order start depth s site args (proj1 M) Depth Visit Here)as(actual & Cur & fp & sp & Fp & Sp & Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as <-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock s)) t ex (proj1 Ms) Run). }
destruct(bitmap_call_length s t args b ls rt v Ms Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock s)) t len fp sp v (proj1 Ms) Len Fit Fp Sp (proj1 Range) Run)
as(bm & _ & _ & End & Globals & Keep).
apply(root_credit_words s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3096.

Module Qz3097.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5f7 Qz6f8 Qz8ad Qz5d5 Qz63 Qz36d Qz1e Qz81 Qz5 Qz18 Qz318.
Open Scope N_scope.
Definition depth_entry_observer(p:prog 64):=match p with
|Seq panLang.Skip (Dec m One _ (Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te")
|_=>false end.
Theorem timed_depth_entry_arenas {F}(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start depth_prepare en ->lower<=clock en ->guest_arenas en.
Proof.
intros M B U P At Cut.
refine(paired_source_arena depth_entry_observer start en depth_prepare lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros [];reflexivity.
- intros [] tail;reflexivity.
Qed.
End Qz3097.

Module Qz3098.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz3094 Qz19a4 Qz870 Qz621 Qz618 Qz612 Qz614 Qz3e2 Qz49c Qz617 Qz2ac Qz3d2 Qz3e4 Qz81 Qz54 Qze3 Qz3 Qz5 Qz19a3 Qz479 Qz18 Qz1e Qz477 Qzd4 Qz17a Qze1 Qz31e Qz318.
Open Scope N_scope.
Definition preparation_funding_call f:=leaves_active f && (fee_name f ||dispatch_reader f ||dispatch_mutates f).




Local Opaque evaluate guest_table dispatch_body.
End Qz3098.

Module Qz3099.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz3094 Qz19a4 Qz870 Qz621 Qz618 Qz612 Qz614 Qz3e2 Qz49c Qz617 Qz2ac Qz3d2 Qz3e4 Qz81 Qz54 Qze3 Qz3 Qz5 Qz19a3 Qz479 Qz18 Qz1e Qz477 Qzd4 Qz17a Qz31e Qze1 Qz318.
Open Scope N_scope.
Import Qz3098 Qzaa2 Qzaa5 Qzaa3 Qz616 Qz615 Qz60c Qz4f5 Qz56 Qz327 Qz31e Qze1.
Definition funding_dispatch_leaf (p:prog 64):=pure_statement p||direct_dispatch_store p.
Definition funding_dispatch_site (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>dispatch_call_site p f|_=>true end.
Example funding_dispatch_plan:invariant_check funding_dispatch_leaf preparation_funding_call dispatch_body=true /\
List.forallb funding_dispatch_site(invariant_sites funding_dispatch_leaf dispatch_body)=true.
Proof. vm_compute;split;reflexivity. Qed.


Local Opaque evaluate guest_table dispatch_body.


Definition preparation_account_invocations {F}(en:state 64 F) ev rec cap:=forall site f args,
List.In site(invariant_sites funding_dispatch_leaf dispatch_body) ->calls_here site f args ->dispatch_remaining_writer f=true ->
f<>strlit "compute_jumpdests" ->leaves_active f=true ->preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site f args.
Theorem preparation_credit_from_invocations {F}(start en:state 64 F) ev rec msg cap:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start dispatch_body en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->preparation_account_invocations en ev rec cap ->
(forall site args,List.In site(invariant_sites funding_dispatch_leaf dispatch_body) ->calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->
preserves_phrase dispatch_body en(fun s=>root_credit s ev rec cap)dispatch_body.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(checked_sites_sound dispatch_body en _ (fun x y=>root_credit_frame x y ev rec cap)
funding_dispatch_leaf preparation_funding_call dispatch_body (proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+ exact(pure_funding_phrase dispatch_body en site ev rec cap (proj1 Me) Pure).
+ exact(dispatch_direct_funding en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active & Cases).
destruct(fee_name f)eqn:Fee.
+ unfold fee_name in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
* exact(root_fee_invocation dispatch_body en site args ev rec cap Me Geo).
* exact(root_state_fee_invocation dispatch_body en site args ev rec cap Me Geo).
+ destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(dispatch_remaining_writer f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(protected_root_credit dispatch_body en site f args ev rec cap (proj1 Me) Active).
intros s b ls rt At Enter a InA;destruct(dispatch_reader f)eqn:Read.
* pose proof(path_code _ _ (proj1 Me) _ _ At)as C.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];
pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st C No R)as Bad;discriminate Bad.
* destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:funding_dispatch_site site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan) site I)).
assert(Copy:dispatch_copy_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply dispatch_copy_exact in Copy;subst site;destruct Here as(_ & Eq);change(dispatch_copy_args=args)in Eq;subst args.
exact(dispatch_copy_separates_scratch start s b ls rt a M Base (reached_trans _ _ _ _ _ _ Root At) Enter
(proj1(preparation_funding_cell en ev rec a Geo Low InA))).
-- destruct(dispatch_writer_classes f Cases)as[Fee'|Data].
++ change(fee_name f=true)in Fee';congruence.
++ pose proof(dispatch_remaining_class f Data Different);congruence.
Qed.
End Qz3099.

Module Qz309a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz63 Qz3094 Qz3097 Qz3099 Qzf1b Qzcfd Qzd0e Qzd08 Qzd0b Qzd0d Qz6b4 Qz60f Qzaa5 Qzaa6 Qz36d Qz621 Qz3d2 Qz49c Qz3e2 Qz8ad Qz6f8 Qz2ac Qz4a Qz54 Qz18 Qz1e Qz5 Qz81 Qz479 Qz31e Qze3 Qze1 Qz23 Qz450 Qz3e4 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatch_body.
Lemma preparation_remaining_account f:dispatch_remaining_writer f=true ->f<>strlit "compute_jumpdests" ->List.In f account_queries.
Proof.
unfold dispatch_remaining_writer;rewrite existsb_exists;intros(g & In & E) Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem arena_account_funding_from_tables input ctxt s0 k depth en ev rec cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
guest_arenas depth ->reached Qz1e.entry_call start depth_prepare depth ->
reached depth_prepare depth dispatch_body en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
(forall a,List.In a(root_funding_words ev rec) ->reusable_dispatch_setters en a) ->preparation_account_invocations en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(Qz450.declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Depth)as C.
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as Root.
destruct(reached_depth_record_order start depth (proj1 M) Depth)as(_ & actual & Current & Init).
rewrite Ptr in Current;injection Current as <-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(run_keeps_key _ _ Keys (b,set_locals ls(dec_clock s)) Cs
(allowed_callee _ _ Keys _ _ _ _ _ _ Cs Enter Active) r t Run). }
apply(root_credit_words s t ev rec cap Live (G _ (proj1 active_writer_table)) (G _ (proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof;
destruct InA as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:dispatch_order en a).
{ intros p u Seen Mark;pose proof(reached_trans _ _ _ _ _ _ Body Seen)as Hit.
destruct(depth_reached_order depth u (w2n rec)p C Init Hit Mark)as(fp & sp & Fp & Sp & Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(depth_observed_arenas start depth u p M Base Depth Arena Hit Mark)]. }
exact(reusable_dispatch_setter_frame input ctxt s0 k en a (memory s a) D Root ltac:(lia) Order (Tables a InA)
site f args (preparation_remaining_account f Class NotBitmap) Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End Qz309a.

Module Qz309b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz309a Qz3099 Qzf1b Qz874 Qz159 Qz1e Qz3 Qz5 Qz81 Qz31e Qz36d Qz621 Qz3e2 Qz18 Qz8ad Qz49f Qz23 Qz450 Qz4a0 Qz49c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition preparation_setter_layout {F}(en:state 64 F) (ev rec:word 64):Prop:=
forall a,List.In a(root_funding_words ev rec) ->reusable_dispatch_setters en a.
End Qz309b.

Module Qz309c.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3094 Qz61a Qz614 Qz3d2 Qz49c Qz3e2 Qz479 Qz55 Qz18 Qz3 Qz60c Qz618 Qz617 Qz616 Qz36d Qz5 Qz81 Qz54 Qz2ac Qz4a Qz8c Qz50 Qz51 Qz74 Qz149 Qzaad Qze1 Qz173 Qzd4 Qz1 Qz4f5 Qz56.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem funded_depth_body {F}(en:state 64 F) ev rec msg cap:
mapped en ->separated_records ev rec [] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall site f args,depth_helper f=true ->Qz31e.calls_here site f args ->
preserves_invocation depth_prepare en(fun s=>root_credit s ev rec cap)site f args) ->
preserves_phrase depth_prepare en(fun s=>root_credit s ev rec cap)depth_prepare.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(invariant_check_sound depth_prepare en _ (fun s t=>root_credit_frame s t ev rec cap)
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(pure_funding_phrase _ _ _ _ _ _ (proj1 M) Pure)|].
destruct(prepare_store_exact _ Store)as[->|[->| ->]].
+ intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl.
apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
refine(store_above s t _ _ _ (w2n ev+200) (path_mapped _ _ _ _ M At)
(gas_address_eval s _ ev 200 (proj1(proj1 Live))) _ Run a _).
* rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* destruct InA as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact(clear_root_spill_funding depth_prepare en ev rec cap Geo).
+ intros s r t At Live Run Flow;pose proof(normal_store_flow _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reservoir_message_read en s ev msg (proj1 M) Ev (scalar_frame_access en ev 112 M (proj1 Geo) ltac:(lia) eq_refl) Link At)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
pose proof(frame_slot_read s ev 72 w (proj1(proj1 Live)) (scalar_frame_access s ev 72 Ms (proj1 Geo) ltac:(lia) eq_refl) Read)as Value.
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w 48)LocalMsg) Value Run)as(_ & _ & Keep).
pose proof(proj2(store_keeps_bindings s t _ _ Run))as Gl;apply(root_credit_words s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(preparation_funding_cell en ev rec a Geo Low InA))as Floor.
subst a;rewrite frame_slot_offset in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund (vs & _ & Lookup & _) Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(root_credit_frame s z ev rec cap (arithmetic_read_only_sound _ (@no_reads_sound F)
(function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) z r Cs Run) Fund).
Qed.
End Qz309c.

Module Qz309d.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz618 Qz612 Qz614 Qz3e2 Qz49c Qz3d2 Qz3e4 Qz81 Qz54 Qze3 Qze1 Qz5 Qz3 Qz479 Qz18 Qz31e Qz617 Qz616 Qz60c Qzaa4 Qz173.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=
if fee_name f then true else if leaves_active f && bounded_writers spatial writer_depth f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:separated_records ev rec [].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->spatial f=true ->
Qz81.entry_call s f args b ls rt ->funding_writes b(set_locals ls(dec_clock s)) ev rec.
Local Opaque evaluate guest_table guestAst.


End Calls.
End Qz309d.

Module Qz309e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3094 Qz61a Qz614 Qz3d2 Qz49c Qz3e2 Qz479 Qz55 Qz18 Qz3 Qz60c Qz618 Qz617 Qz616 Qz36d Qz5 Qz81 Qz54 Qz2ac Qz4a Qz8c Qz50 Qz51 Qz74 Qz149 Qzaad Qze1 Qz173 Qzd4 Qz1 Qz4f5 Qz56.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qz3096 Qz309a Qz309b Qz3099 Qz309c Qz49c Qz17a Qz4a0 Qz619 Qzaaf Qzaae Qz621 Qz8b1 Qz18 Qz1e Qz54 Qz2ac Qze3 Qz23 Qz450 Qz4e8 Qz31e Qz8ad Qz6f8.
Import Qz309d Qzcf7 Qzab0 Qzab1 Qz86f Qz17b Qz3e4 Qz17c Qz478.
Definition delegation_spatial f:=delegation_data f ||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition delegation_byte(p:prog 64):=match p with StoreByte a e=>header_byte a e|_=>false end.
Definition delegation_leaf p:=pure_statement p||delegation_byte p||copy_mark p.
End Qz309e.

Module Qz309f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8 Qz1c7 Qz4fb.
Import Qz4fc Qzdf9 Qzdc3 Qz4a.
Definition root_message_amount {F}(s:state 64 F)msg:=cell_nat s msg 40<=16777216 \/gas_cell s msg 40=panSem.Word(n2w 30000000).


Import Qz776 Qz771 Qz5d5 Qz8ae.
Lemma route_amount_after_output {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached Qz1e.entry_call start route_body s ->has_word s(strlit "msg")msg ->allocated_operand s msg /\root_message_amount s msg) ->
reached Qz1e.entry_call start (plain_route(strlit "process_message"))last ->has_word last(strlit "msg")msg ->
root_message_amount last msg.
Proof.
intros M Source At Msg;destruct(recover_route _ _ _ _ _ _ ordinary_route_checked (proj1 M) At)as(entry & R & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps)as Earlier.
change(follows_route(out_path++[seq_first;conditional_no])route_body entry (plain_route(strlit "process_message"))last)in Steps.
destruct(follows_app _ _ _ _ _ _ Steps)as(p & u & Prefix & Suffix).
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
destruct(output_prefix_slot entry u p C Prefix)as(Slot & ->);apply ordinary_selector_state in Suffix;subst last.
assert(Name:has_word entry(strlit "msg")msg)by(unfold has_word;rewrite <-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp & fp & sp & Ptr & Ord & End & _) & Gas).
assert(Reg:allocated_region entry msg)by(exists hp,fp,sp;auto).
pose proof(output_prefix_memory entry u _ msg C Reg Prefix (msg+n2w 40)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold root_message_amount,cell_nat,gas_cell in *;now rewrite Keep.
Qed.
End Qz309f.

Module Qz30a0.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Parameters.
Import Qz49e Qz2e8 Qz3da Qz63 Qz197 Qz1e Qz3de Qz3b4 Qzde.
Theorem root_open_exact_credit {F}(s t:state 64 F) parent prev msg ret:
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart ->empty_word s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 0) ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\separated_records child rec [] /\root_credit t child rec (cell_nat s msg 40) /\spendable t child=cell_nat s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp & fp & sp & (Hp & Fp & Sp) & Lo & High & Floor & Order & Top & Align).
assert(Gap:w2n msg+176<=w2n fp) by lia;assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt fp);lia).
destruct(gas_cell s msg 120) as[len] eqn:L;destruct(gas_cell s msg 40) as[reg] eqn:R;destruct(gas_cell s msg 48) as[bank] eqn:B.
pose proof(returned_frame_open_length s t parent msg fp sp len ret M Ev Msg Fp Sp Order (or_introl Gap) Fit L E) as Length.
destruct(heap_root_gas_layout s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)
as(child & rec & -> & Ct & Kind & Et & Sep & Room & Reg & Reserve & _).
destruct(frame_open_marks_and_spill s t parent (n2w 0) msg fp sp len reg bank (ValWord child) M Empty Ev (ex_intro _ prev Cur)
K Msg Fp Sp Order (or_introl Gap) Fit L Length R B E) as(c & Eq & _ & _ & _ & Spill);injection Eq as <-.
destruct(open_returns_record s t _ (proj1 M) ltac:(exists fp,sp;repeat split;assumption) E) as(c & Eq & Record);injection Eq as <-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f []]]|]].
assert(Same:spendable t child=cell_nat s msg 40)by(unfold spendable,cell_nat;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End Qz30a0.

Module Qz30a1.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Parameters.
Import Qz49e Qz2e8 Qz3da Qz63 Qz197 Qz1e Qz3de Qz3b4 Qzde.
Import Qz32b Qz1da Qz36d Qzc Qz10.
Import Qz3b6.

Import Qz329 Qz328 Qz327 Qz51 Qz50 Qz7.
Import Qz4f5 Qz3e2 Qz60c Qz479 Qz473 Qz477 Qz31e.
Import Qz60d Qz49c Qz617 Qz616 Qz3e4 Qz17a Qz17b Qze3.
Import Qz4a0 Qz49f Qz776 Qz771 Qz775 Qz45b Qz4fc Qz4a6 Qz4fe Qz4ff.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qz450 Qz771 Qz3b7 Qz36d Qz32b Qz309f Qz30a0 Qz5d5 Qz2ac Qz3e2 Qz60e Qz6f6 Qz1421 Qz3b9 Qz3c3 Qz4a0 Qz8ae.
Definition exact_regular_meter {F}(s:state 64 F) child rec gas:=
singleton_root s child rec /\spendable s child=gas /\exists n,reflected_potential 1 s=Some n /\gas+1<=n<=gas+2.
Lemma reflect_exact_root_credit {F}(s:state 64 F) ev rec gas:Qz3e2.root_credit s ev rec gas ->spendable s ev=gas ->exact_regular_meter s ev rec gas.
Proof.
intros ((E & C & Chain) & Bound) Value.
assert(Tag:gas_cell s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _ [] |- _=>inversion H end).
assert(Single:singleton_root s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(singleton_reflected_weight s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
Theorem prepared_meter_from_classification input ctxt s0 k s lower (fallback:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall proc msg,lower<=clock proc ->reached Qz1e.entry_call start process_body proc ->has_word proc(strlit "msg")msg ->
(message_operand proc msg /\root_message_amount proc msg) \/fallback) ->lower<=clock s ->reached Qz1e.entry_call start prepared s ->
fallback \/
exists u child rec gas work,reached Qz1e.entry_call start after_open_site u /\evaluate(preparation,u)=(None,s) /\
source_work statement_steps preparation u=Some work /\separated_records child rec [] /\(gas<=16777216 \/gas=30000000) /\exact_regular_meter u child rec gas /\
((exact_regular_meter s child rec gas /\work=skipped_cost) \/exists en fin ret j,
reached preparation u depth_prepare en /\exact_regular_meter en child rec gas /\evaluate(depth_prepare,en)=(Some(panSem.Return ret),fin) /\
source_work statement_steps depth_prepare en=Some j /\memory_globals s=memory_globals fin /\work=prep_base+j).
Proof.
intros D start Fund Time Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
destruct(timed_preparation_origin start s C Site)as(x & u & en & z & ret & T & Open & Enter & Body & Kind & (msg & Msg & Arg) & Same & Back & At & Prep).
destruct(timed_root_message start x msg C Open Arg)as(proc & Earlier & Process & Name & Frame).
destruct(Fund proc msg ltac:(lia) Process Name)as[(Operand & Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(message_operand_frame proc en msg From Operand)as(Arena & Range & Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=cell_nat en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,cell_nat,gas_cell;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold gas_cell in Fixed;now rewrite Fixed]. }
pose proof(installed_frame_words input ctxt s0 k _ _ en(strlit "evm_empty") D Enter ltac:(cbn;auto))as Empty.
destruct(installed_frame_words input ctxt s0 k _ _ en(strlit "cur_cont") D Enter ltac:(cbn;auto))as(prev & Cur).
destruct(installed_frame_words input ctxt s0 k _ _ en(strlit "ev") D Enter ltac:(cbn;auto))as(parent & Ev).
destruct(root_open_exact_credit en z parent prev msg ret (path_mapped _ _ _ _ M Enter) Arena Range Empty Ev Cur Kind Msg Body)as(child & rec & _ & Geo & Credit & Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,memory_globals v=memory_globals z ->exact_regular_meter v child rec gas).
{ intros v Eq;apply(reflect_exact_root_credit v child rec gas (root_credit_frame z v _ _ _ Eq Credit)).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(source_work_total statement_steps preparation u)as(work & W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(normal_preparation_mapped_trace u s work (path_code _ _ C _ _ At) Prep W)as[(Eq & Price)|(e & f & v & j & _ & Eq & Eval & Grade & Final & Price & _ & R)].
- left;exact(conj(Copy s (eq_trans Eq Back)) Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e (eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End Qz30a1.

Module Qz30a2.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Parameters.
Import Qz49e Qz2e8 Qz3da Qz63 Qz197 Qz1e Qz3de Qz3b4 Qzde.
Import Qz32b Qz1da Qz36d Qzc Qz10.
Import Qz3b6.

Import Qz329 Qz328 Qz327 Qz51 Qz50 Qz7.
Import Qz4f5 Qz3e2 Qz60c Qz479 Qz473 Qz477 Qz31e.
Import Qz60d Qz49c Qz617 Qz616 Qz3e4 Qz17a Qz17b Qze3.
Import Qz4a0 Qz49f Qz776 Qz771 Qz775 Qz45b Qz4fc Qz4a6 Qz4fe Qz4ff.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qz450 Qz771 Qz3b7 Qz36d Qz32b Qz309f Qz30a0 Qz5d5 Qz2ac Qz3e2 Qz60e Qz6f6 Qz1421 Qz3b9 Qz3c3 Qz4a0 Qz8ae.
Import Qz30a1.
Import Qzd78 Qze63 Qz382 Qz89d.






Definition preparation_meter_capped {F}(cap:N)(start post:state 64 F):=
exists u child rec gas work,reached Qz1e.entry_call start after_open_site u /\evaluate(preparation,u)=(None,post) /\
source_work statement_steps preparation u=Some work /\separated_records child rec [] /\(gas<=cap) /\exact_regular_meter u child rec gas /\
((exact_regular_meter post child rec gas /\work=skipped_cost) \/exists en fin ret j,
reached preparation u depth_prepare en /\exact_regular_meter en child rec gas /\evaluate(depth_prepare,en)=(Some(panSem.Return ret),fin) /\
source_work statement_steps depth_prepare en=Some j /\memory_globals post=memory_globals fin /\work=prep_base+j).
End Qz30a2.

Module Qz30a3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3094 Qz61a Qz614 Qz3d2 Qz49c Qz3e2 Qz479 Qz55 Qz18 Qz3 Qz60c Qz618 Qz617 Qz616 Qz36d Qz5 Qz81 Qz54 Qz2ac Qz4a Qz8c Qz50 Qz51 Qz74 Qz149 Qzaad Qze1 Qz173 Qzd4 Qz1 Qz4f5 Qz56.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qz63 Qz3097 Qz3096 Qz309a Qz309b Qz3099 Qz309c Qz49c Qz17a Qz4a0 Qz619 Qzaaf Qzaae Qz621 Qz8b1 Qz18 Qz1e Qz54 Qz2ac Qze3 Qz23 Qz450 Qz4e8 Qz31e Qz8ad Qz6f8.
Definition delegation_funding_at {F}(en:state 64 F) ev rec cap:=
(forall site args,calls_here site(strlit "set_delegation")args ->
preserves_invocation depth_prepare en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\
(forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End Qz30a3.

Module Qz30a4.
Import Base.
Import extra.

Import Qz1ff2 Qzd4 Qz3 Qz17c Qz4e8 Qz60f Qz1218 Qz326 Qz2ec Qz3c9 Qz1898 Qz3e4 Qz172e Qz4a Qz3e3 Qz172f Qz8b1 Qz127b Qz23 Qz1ed0 Qz1fee Qze5c Qz1bea Qz1ff0 Qz3de Qz473 Qz18 Qz186f Qz1da Qz197a Qz36d Qz171a Qz2ac Qz5d5 Qz10 Qz3d2 Qz616 Qz1fe8 Qz1fe6 Qz18bd Qz3dc Qz1b5f Qz1ecd Qz12d3 Qzd78 Qze5f Qze1 Qz18b3 Qz1870 Qz81 Qz54 Qz165f Qz321 Qz18ad Qz60b Qze3 Qz5 Qz1e Qzc Qz12c1 Qz8b3 Qz1b61 Qz18ac Qze63 Qz1732 Qz1871 Qz173 Qz8f Qz60e.
Import HostMemory.
Import Qz2f01 Qz2ef1 Qz207e BBCopy Qz2078 Qz2069 Qz2008 Qz1f4d Qz450 Qz188a Qz23 Qz2ef3 Qz18 Qz5d5 Qz2fa4 Qz2f7a Qz2fa3 Qz5 Qz2f7e Qz1e Qz2ee8 Qz2ef0 Qz2f0a Qz2f0b Qz2f1c Qz2f20 Qz2e98 Qz2e9a Qz2eb3 Qz2ed7 Qz2ee4 Qz2ee5.
Import Parameters SourceSemantics.
Import Qz2f79.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz20cc Qz20d0.

Import Qz209f.

Import Qz1.
Import Qz8b7.

Import Qz1b3.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz5f7 Qz189a.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz188a Qz1895 Qz3c9 Qz1a9 Qz4a Qz54.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz1f4d.
Import Qz2097 Qz20cb Qz2093 Qz2092 Qz20f8.
Import Qz3090 Qz2f7a Qz2fa4 Qz1ff6 Qz1fc7 Qz1b9e Qz1b9c Qz1f4e BBPc Qz1ffb BBJump BBSwap Qz2001 Qz2003 Qz2005 Qz2006 Qz2008 BBCopy Qz2069 Qz206a Qzfb0 Qz1dc1 Qz1874 Qz1898 Qz3091 Qz3092 Qz3093.
Import Qz2f1c.
Import Qz1f55 Qzaaf Qz8b1 Qz55 Qzde Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz1f54 Qz60f Qz4e8 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Import Qz1bd7 Qz1bd3.
Import Qz18b1 Qzcf9 Qzcf8 Qz150a.
Import Qz309e Qzd04 Qz60e.
Import Qz309d Qzcf7 Qzab0 Qzab1 Qz86f Qz17b Qz3e4 Qz17c Qz478.
Import panSem.
Import Qz49c Qz3d2 Qz3e4 Qz81 Qz54 Qze3 Qze1 Qz5 Qz3 Qz479 Qz18 Qz31e Qzaa4 Qz173.
Import Qzab0 Qzab1.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzcf7 Qz309e.
Import ffi.
Import lemmas.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Qz49e Qz2e8 Qz3da Qz63 Qz197 Qz1e Qz3de Qz3b4 Qzde.
Import Qz1da Qzc Qz10.
Import Qz3b6.

Import Qz329 Qz328 Qz327 Qz51 Qz50 Qz7.
Import Qz4f5 Qz60c Qz479 Qz473 Qz477 Qz31e.
Import Qz60d Qz49c Qz617 Qz616 Qz3e4 Qz17a Qz17b Qze3.
Import Qz49f Qz776 Qz775 Qz45b Qz4fc Qz4a6 Qz4fe Qz4ff.
Import Qz771 Qz3b7 Qz36d Qz32b Qz309f Qz30a0 Qz2ac Qz3e2 Qz60e Qz6f6 Qz1421 Qz3b9 Qz3c3 Qz4a0 Qz8ae.
Import Qz30a1.
Import Qzd78 Qze63 Qz382 Qz89d.
Import Qze34 Qze36 Qz6f8 Qz8ad Qz5d5 Qz30a2 Qz450.
Import Qz630.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3094 Qz61a Qz614 Qz3d2 Qz49c Qz3e2 Qz479 Qz55 Qz18 Qz3 Qz60c Qz618 Qz617 Qz616 Qz36d Qz5 Qz81 Qz54 Qz2ac Qz4a Qz8c Qz50 Qz51 Qz74 Qz149 Qzaad Qze1 Qz173 Qzd4 Qz1 Qz4f5 Qz56.
Import SourceSemantics.
Import Qz3096 Qz309a Qz309b Qz3099 Qz309c Qz49c Qz17a Qz4a0 Qz619 Qzaaf Qzaae Qz621 Qz8b1 Qz18 Qz1e Qz54 Qz2ac Qze3 Qz23 Qz450 Qz4e8 Qz31e Qz8ad Qz6f8.
Import Qz30a3.
Import Qz3097 Qz18b3 Qze17 Qze01 Qz5d5 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* The delegation helpers whose writes are not already placed keep every
   word above the scratch floor. Only the fee statements touch the gas
   words, so no offset has to be excluded here. *)



Lemma quiet_delegation_words input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->scratchStart<=w2n addr ->
forall p u g xs q loc sh,reached deleg_body en p u ->calls_here p g xs ->delegation_spatial g=true ->delegation_unproved g=false ->
Qz81.entry_call u g xs q loc sh ->table_writes_separate q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
pose proof(reached_trans _ _ _ _ _ _ Root Visit) as All.
unfold delegation_spatial in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(delegation_cases g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+ exact(heap_table_constructor_writes start u p xs q loc sh addr M Base All Call Entry Floor).
+ exact(delegation_nibble_writes input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).

Qed.

Definition marked_writers {F} root(start:state 64 F) ev rec:=forall site s f args b ls rt,
reached root start site s ->calls_here site f args ->delegation_spatial f=true ->Qz1bd8.hash_site site f=true ->
Qz81.entry_call s f args b ls rt ->funding_writes b(set_locals ls(dec_clock s)) ev rec.
Definition marked_spatial f:=checked_writer_sites delegation_spatial Qz1bd8.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=
if fee_name f then true else if leaves_active f && marked_spatial f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:invariant_check delegation_leaf (marked_funding 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma marked_spatial_sound {F} root(start:state 64 F) ev rec:code start=guest_table ->marked_writers root start ev rec ->
forall site s f args b ls rt a,reached root start site s ->calls_here site f args ->marked_spatial f=true ->
Qz81.entry_call s f args b ls rt ->List.In a(root_funding_words ev rec) ->table_writes_separate b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(checked_writer_sites_sound delegation_spatial Qz1bd8.hash_site root start a C
(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA) 12 site s f args b ls rt At Here _ Enter).
unfold marked_spatial in Good;cbn[checked_writer_sites]in Good|-*;destruct(delegation_spatial f);[|exact Good].
unfold Qz1bd8.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.

Theorem marked_calls_sound {F} root(start:state 64 F) ev rec cap:mapped start ->separated_records ev rec [] ->marked_writers root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->calls_here site f args ->
preserves_invocation root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(fee_name f)eqn:Fee.
1,3:unfold fee_name in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;
first[exact(root_fee_invocation root start site args ev rec cap M Geo)|exact(root_state_fee_invocation root start site args ev rec cap M Geo)].
all:destruct(leaves_active f &&marked_spatial f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(protected_root_credit root start site f args ev rec cap (proj1 M) Active);
intros s b ls rt At Enter a InA;exact(marked_spatial_sound root start ev rec (proj1 M) Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(invariant_check_sound root start _ (fun x y=>root_credit_frame x y ev rec cap) pure_statement
(marked_funding fuel) (fun p Pure=>pure_funding_phrase root start p ev rec cap (proj1 M) Pure) IH body Good)as Keep.
apply(Keep _ _ _ Inside (root_credit_frame s (set_locals ls(dec_clock s)) ev rec cap eq_refl Prior) E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.

Theorem marked_delegation_credit {F}(start en:state 64 F) ev rec cap:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->
marked_writers deleg_body en ev rec ->
preserves_phrase deleg_body en(fun s=>root_credit s ev rec cap)deleg_body.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(invariant_check_sound deleg_body en _ (fun s t=>root_credit_frame s t ev rec cap) delegation_leaf
(marked_funding 10) _ (marked_calls_sound deleg_body en ev rec cap Me Geo Writers 10)
deleg_body marked_delegation_checked).
intros p Q;unfold delegation_leaf in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(pure_funding_phrase _ _ _ _ _ _ (proj1 Me) Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(path_code _ _ (proj1 Me) _ _ At)as C.
apply(root_credit_words s t ev rec cap Live).
+ exact(run_keeps_key _ _ (proj1 active_writer_table) (StoreByte e e0,s) C eq_refl r t Run).
+ exact(run_keeps_key _ _ (proj2 active_writer_table) (StoreByte e e0,s) C eq_refl r t Run).
+ intros a InA;assert(Floor:=proj1(preparation_funding_cell en ev rec a Geo Low InA)).
refine(run_memory_cell (StoreByte e e0) s a C _ (StoreByte e e0,s)(reached_root _ _) eq_refl r t Run).
refine(direct_writer_footprint (fun _ _=>false) header_byte (fun _=>false) (StoreByte e e0) s a Header _ _ _).
* intros site u f args b ls rt Visit Here Bad;discriminate Bad.
* intros ad va u dst val Visit Bad;discriminate Bad.
* intros ad va u dst Visit Mark Dest;exact(reached_header_address start u ad va dst a M B Floor
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Visit)) Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(marked_left_source _ _ _ _ _ _ Parent eq_refl (proj1 M)
(reached_trans _ _ _ _ _ _ Root At) Copy)as ->.
refine(preserves_plain_call deleg_body en _ (fun x y=>root_credit_frame x y ev rec cap) None _ _ eq_refl _ s r t At Live Run Flow).
apply(protected_root_credit deleg_body en code_copy (strlit "memcpy") copy_args ev rec cap (proj1 Me) eq_refl).
intros u b ls rt Hit Enter a InA;exact(reached_code_copy start u code_copy copy_args b ls rt a M B
(proj1(preparation_funding_cell en ev rec a Geo Low InA)) (reached_trans _ _ _ _ _ _ Root Hit) eq_refl (conj eq_refl eq_refl) Enter).
Qed.




(* timed_depth_runs with the preparation it belongs to kept in view, so the
   authorization rows at that preparation apply. *)
End Qz30a4.

Module Qz30a5.
Import Qz3088.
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
Import Qz2e3 Qz2c8 Qz2c7.
Import Qz2ac Qz150a Qz1fd9 Qz1bd8.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz60f Qz63.
Import Qz4cb Qz2bc Qz491 Qz48f Qz48e.
Import Qzd0e Qz1fd9 Qz1bd8 Qz89d Qz18b3 Qz308c Qzf1b.
Import Qz1fe6.
Import Qz308d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem empty_local_root_actions input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(depth_prepare,en))) ->empty_depth_authorizations en ->root_actions_at start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(reached_depth_record_order start en (evaluate_decls_functions _ guestAst s0 D) Depth)as(Cursor & actual & Ptr & Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as <-.
assert(Raw:forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz81.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
table_writes_separate b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(descendant_write_separation deleg_body entry b _ addr(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)
ltac:(lia) Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia.
- apply(cursor_order_for start en rec _ (evaluate_decls_functions _ guestAst s0 D) Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(initialized_delegation_words input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=guest_table) by exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth).
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold depth_helper in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(protected_root_tag _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter) Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply single_root_credit in Credit.
pose proof(path_code _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One))) by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Body:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:gas_cell s ev 112=panSem.Word msg).
{ apply(original_dispatch_message en s ev msg site args C Value);try assumption.
apply(authorization_message_cell en ev msg Me (proj1 Root) Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16) by(apply frame_slot_offset;pose proof(proj1 Cells);lia).
assert(Ord:dispatch_order entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(depth_observed_arenas start en u q M (declaration_base _ _ _ D) Depth EntryArena (reached_trans _ _ _ _ _ _ Body Seen) Mark). }
destruct(depth_reached_order en u (w2n rec) q C Init (reached_trans _ _ _ _ _ _ Body Seen) Mark)as(fp & sp & Fp & Sp & Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(last_inside _ _ _ _ _ _ Body Run)as T;lia).
pose proof(dispatch_from_account_frames input ctxt s0 k entry ev msg (rec+n2w 16)%w r t D
(reached_trans _ _ _ _ _ _ Depth Body)(proj1 Credit) Cells V Ext ltac:(lia) ltac:(lia)
(bitmap_order_frames_cell entry _ _ (path_mapped _ _ _ _ Me Body) Ord) (reusable_dispatch_setter_frame input ctxt s0 k entry (rec+n2w 16)%w (memory entry(rec+n2w 16)%w) D (reached_trans _ _ _ _ _ _ Depth Body) ltac:(lia) Ord
(timed_setter_frames start entry t r (lower+1) _ Setters (reached_trans _ _ _ _ _ _ Depth Body) Run Flow End)) Run Flow) as Mem.
assert(Allowed:leaves_active(strlit "prepare_dispatch")=true) by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (dispatch_body,entry) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
apply single_root_credit;destruct Credit as(E & Cur & K);unfold singleton_root;rewrite(G _ (proj1 active_writer_table)),(G _ (proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold gas_cell;rewrite Mem;exact K]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1732 Qz1731 Qz172f Qz172e Qz36d Qz618 Qzaae Qzaaf Qz870 Qz621 Qzcf7 Qzaa2 Qzaa5 Qzaa3 Qzd04 Qzcf9 Qzab0 Qzcf8 Qz4e8 Qzde Qz2ec Qzd4 Qz17a Qz3e4 Qz17c Qz18 Qz23 Qz450 Qz173 Qze3 Qz1e Qz81 Qze1 Qz31e Qz5 Qz3.
Import Qzd05 Qzd0e Qzcfd Qz60f Qzd0d Qzd0b Qz63 Qz17b Qz473.
Import Qz2ac Qz4a Qz150a Qz1fd9.
Import Qz89d Qz1bd8 Qz18b3 Qz308c Qzf1b.
Import Qz1fe6.
Import Qz2cff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:
FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem empty_local_log_outcomes input ctxt initial k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(depth_prepare,en))) ->empty_depth_authorizations en ->log_outcomes_at start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh
Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached depth_prepare en q v ->calls_here q(strlit "set_delegation")xs ->
Qz81.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/
(w2n a<w2n c /\fresh_log_field_region ev c) ->table_writes_separate bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
assert(Id:bd=deleg_body).
{ destruct Enter as(vs & _ & L & _);exact(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At) Fn L). }
subst bd;pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(empty_local_delegation_frame input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active
(proj1 Record) Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp & sp & Fp & Sp & R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);
destruct Fresh as(l & data & Below & Buffer & Header & _);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold depth_helper in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(run_memory_cell body(set_locals ls(dec_clock s))cell Cs
(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region)))
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs & Operands & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in *.
assert(Entered:reached depth_prepare en dispatch_body inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_trans _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:gas_cell s ev 112=panSem.Word msg).
{ apply(original_dispatch_message en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l & data & Space & Buffer & Header & _);lia).
apply(authorization_message_cell en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter
(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table)
depth_prepare en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:dispatch_order inner cell).
{ intros q u At Mark.
pose proof(reached_trans _ _ _ _ _ _ Entered At)as Within.
split;[|exact(depth_observed_arenas start en u q Map (Qz450.declaration_base _ _ _ D)Depth Arena Within Mark)].
destruct(depth_reached_order en u (w2n a) q Code Order Within Mark)
as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(below_dispatch_offsets ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !frame_address in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(last_inside _ _ _ _ _ _ Entered Run)as T;lia).
exact(separated_dispatch_from_account_frames input ctxt initial k inner ev msg cell result z
D Root Cur Cells Value Extent Watched Away
(bitmap_order_frames_cell inner cell _ (path_mapped _ _ _ _ Me Entered)Ord)
(reusable_dispatch_setter_frame input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result (lower+1) cell Setters Root Run Flow End))Run Flow).
Qed.

Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz2f79.
Import Qz31b Qz8f2 Qz20c8.
Import Qz27d3.
Import Qz20d5 Qz20d4 Qzd52.
Import Qz20b7 Qz27d5 Qz20af Qz20b2 Qz20d1 Qz20cc Qz20d0.

Import Qz209f.

Import Qz1.
Import Qz8b7.

Import Qz1b3.
Import Qz2c.

Import Qz1b4.
Import Qz1b11 Qz127b Qz5f7 Qz189a.
Import Qz2064 Qz20b0 Qz133c Qz1303 Qzf21 Qz188a Qz1895 Qz3c9 Qz1a9 Qz4a Qz54.
Import Qz1b1e Qz1ac2 Qz1b1c Qz1bb6 Qz4b7 Qz1aff Qze93 Qzdde.
Import Qz1b25 Qz1bbe Qz159 Qz1c74 Qzf1e Qze99.
Import Qz2065 Qz1be4 Qz44f Qz1efc.
Import Qz20c4 Qz2090 Qz208f Qz3b9 Qz130e Qz12fe Qz1742 Qz15af Qz205f Qzf46 Qz2e5 Qz1b9 Qzc Qz10 Qzf Qz1b0 Qz8c Qz15ac Qz6f6.
Import Qz27dc Qzc0d Qz11c8.
Import Qz8f3 Qz876 Qz6ad Qz1c6 Qz152b Qzc85 Qz8ec Qz32a Qz1d10 Qz6a3 Qz308f Qz1f4d.
Import Qz2097 Qz20cb Qz2093 Qz2092 Qz20f8.
Import Qz3090 Qz2f7a Qz2fa4 Qz1ff6 Qz1fc7 Qz1b9e Qz1b9c Qz1f4e BBPc Qz1ffb BBJump BBSwap Qz2001 Qz2003 Qz2005 Qz2006 Qz2008 BBCopy Qz2069 Qz206a Qzfb0 Qz1dc1 Qz1874 Qz1898 Qz3091 Qz3092 Qz3093.
Import Qz2f1c.
Import Qz1f55 Qzaaf Qz8b1 Qz55 Qzde Qz1ed6 Qz1d65 Qz1d62 Qz1fd9 Qz1d4e Qz1d50 Qz1d57 Qze3 Qz81 Qz31e Qze1 Qz1e Qz1bd2 Qz1bd6 Qz18 Qz5 Qz3 Qz1bd9 Qz2ac Qz450 Qz23 Qz89d Qz173 Qz36d Qzd4 Qzaae Qz1dac Qz1bcd.
Import Qzd0d Qz63 Qzbcc Qz1fda Qz17a Qz1bd8 Qz1f54 Qz60f Qz4e8 Qz18b0.
Import Qz1da Qz2ea Qz5d5 Qz899 Qz1fe1 Qz1fde Qz1fe5.
Import Qz1bd7 Qz1bd3.
Import Qz18b1 Qzcf9 Qzcf8 Qz150a.
Import Qz309e Qzd04 Qz60e.
Import Qz309d Qzcf7 Qzab0 Qzab1 Qz86f Qz17b Qz3e4 Qz17c Qz478.
Import panSem.
Import Qz49c Qz3d2 Qz3e4 Qz81 Qz54 Qze3 Qze1 Qz5 Qz3 Qz479 Qz18 Qz31e Qzaa4 Qz173.
Import Qzab0 Qzab1.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzcf7 Qz309e.
Import ffi.
Import lemmas.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Qz49e Qz2e8 Qz3da Qz63 Qz197 Qz1e Qz3de Qz3b4 Qzde.
Import Qz1da Qzc Qz10.
Import Qz3b6.

Import Qz329 Qz328 Qz327 Qz51 Qz50 Qz7.
Import Qz4f5 Qz60c Qz479 Qz473 Qz477 Qz31e.
Import Qz60d Qz49c Qz617 Qz616 Qz3e4 Qz17a Qz17b Qze3.
Import Qz49f Qz776 Qz775 Qz45b Qz4fc Qz4a6 Qz4fe Qz4ff.
Import Qz771 Qz3b7 Qz36d Qz32b Qz309f Qz30a0 Qz2ac Qz3e2 Qz60e Qz6f6 Qz1421 Qz3b9 Qz3c3 Qz4a0 Qz8ae.
Import Qz30a1.
Import Qzd78 Qze63 Qz382 Qz89d.
Import Qze34 Qze36 Qz6f8 Qz8ad Qz5d5 Qz30a2 Qz450.
Import Qz630.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3094 Qz61a Qz614 Qz3d2 Qz49c Qz3e2 Qz479 Qz55 Qz18 Qz3 Qz60c Qz618 Qz617 Qz616 Qz36d Qz5 Qz81 Qz54 Qz2ac Qz4a Qz8c Qz50 Qz51 Qz74 Qz149 Qzaad Qze1 Qz173 Qzd4 Qz1 Qz4f5 Qz56.
Import SourceSemantics.
Import Qz3096 Qz309a Qz309b Qz3099 Qz309c Qz49c Qz17a Qz4a0 Qz619 Qzaaf Qzaae Qz621 Qz8b1 Qz18 Qz1e Qz54 Qz2ac Qze3 Qz23 Qz450 Qz4e8 Qz31e Qz8ad Qz6f8.
Import Qz30a3.
Import Qz3097 Qz18b3 Qz308c Qze17 Qze01 Qz5d5 Qz63.
Import Qz30a4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem empty_delegation_callee_words input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
empty_depth_authorizations en ->reached Qz1e.entry_call start depth_prepare en ->
reached depth_prepare en deleg_body entry ->guest_arenas en ->active_child en ev ->scratchStart<=w2n ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
forall q u f xs b ls rt,reached deleg_body entry q u ->calls_here q f xs ->delegation_unproved f=true ->Qz1bd8.hash_site q f=true ->
Qz81.entry_call u f xs b ls rt ->table_writes_separate b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low (proj1 Cells) Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(depth_recipient_seed en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(authorization_table_inputs_sound input ctxt s0 k entry D At
(empty_authorization_source_rows_sound input ctxt s0 k entry ev D At Active Low (proj1 Cells)
(fun v V=>depth_observed_arenas start en v decode_call M (declaration_base _ _ _ D)Depth Arena
(reached_trans _ _ _ _ _ _ Deleg V)eq_refl) Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(reached_trans _ _ _ _ _ _ At Visit)as All.
assert(Matched:lookup_hash_mark q=true)by exact Mark.
pose proof(marked_left_source _ lookup_hash_call Qz1bd3.hash_tail start u q (proj1 Qz1bd3.hash_parents) eq_refl (proj1 M) All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(lookup_hash_writes input ctxt s0 k u b ls rt addr D All Enter High).
- exact(authorization_writer_sound input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(layout_writer_sites entry (path_code _ _ (proj1 M) _ _ At) Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.

Theorem empty_range_delegation_credit input ctxt s0 k lower en ev rec msg gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
empty_depth_authorizations en ->reached Qz1e.entry_call start depth_prepare en ->lower<=clock en ->
separated_records ev rec [] ->scratchStart<=w2n rec ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
root_credit en ev rec gas ->delegation_funding_at en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr & Gap & _);pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev & Cur & _) & _).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:handler_frame_cells ev).
{ apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(timed_depth_entry_arenas start en lower M (Qz450.declaration_base _ _ _ D) U P Root Cut)as Arena.
assert(Up:forall a,List.In a(root_funding_words ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a [[<-|[<-|[<-|[]]]]| ->];rewrite frame_slot_offset by lia;lia. }
assert(Body:forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->
b=deleg_body /\reached depth_prepare en deleg_body(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
set(st:=set_locals ls(dec_clock s)) in *.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Top.
refine(marked_delegation_credit start st ev rec gas M (Qz450.declaration_base _ _ _ D) Top Geo Low _
st r z (reached_root _ _) (root_credit_frame s st ev rec gas eq_refl Live) Run _).
+ intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a (or_introl InA))as Ua.
destruct(delegation_unproved f)eqn:Un.
* exact(empty_delegation_callee_words input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(cursor_order_for start en rec _ (proj1 M) Root Cur Ua) p u f xs q loc sh Hit Call Un Mark Entry).
* assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(quiet_delegation_words input ctxt s0 k st a D Top ltac:(lia) p u f xs q loc sh Hit Call Class Un Entry).
+ destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
pose proof(Up _ (or_intror eq_refl))as Ua.
refine(empty_local_delegation_frame input ctxt s0 k en _ ev msg (ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(cursor_order_for start en rec _ (proj1 M) Root Cur Ua) _).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !frame_slot_offset in Eq by lia;lia|]);exact Li.
Qed.

(* timed_depth_runs with the preparation it belongs to kept in view, so the
   authorization rows at that preparation apply. *)
End Qz30a5.

Module Qz30a6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qze6 Qzf7.
Import Qz3b7 Qz32b Qz3b6 Qz31b.
Local Opaque guest_table guestAst evaluate.
Import Lia.
Import Qz771.
Open Scope N_scope.
Lemma snapshot_tick {F}(v z:state 64 F):
child_run root_snapshot_bind v snapshot_before_start z ->clock z+1<=clock v.
Proof.
intros E;unfold root_snapshot_bind in E;inversion E;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;
change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem timed_snapshot_tick {F}(start x:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start process_launch_tail x ->exists s z,clock x+1<=clock s /\
reached Qz1e.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz1e.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2.
apply snapshot_bind_exact in Mark;subst p;pose proof(snapshot_tick _ _ Step)as Tick.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 Qz1e.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3.
apply prepared_exact in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[lia|auto].
Qed.
End Qz30a6.

Module Qz30a7.
Import Qz30a5.
Import Qz308a Qz30a6.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz610 Qz4e8 Qz611.
Import Qz61a Qz36d Qz51 Qz50 Qz10.
Import Parameters.
Import Qze3 Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz771 Qz6f8 Qz5d5 Qz5f7 Qz450 Qz63 Qz8ad.
Import Qzd07 Qze43.
Import Qz3b4 Qzde.
Import Qz1fe6 Qz18b3 Qz308c Qz308d.
Theorem prepared_message_root_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->lower<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=guest_table) by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start) by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
destruct(timed_snapshot_tick start x C At) as(s & z & Clock & Site & Store & Same & w & V).
destruct(timed_preparation_origin start s C Site) as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op) as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg lower Map (paired_earlier_constructors start lower Map Base Prior Saved) ltac:(lia) Process Ptr) as Extent.
pose proof(paired_message_arenas start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia)) as Arenas.
assert(A:guest_arenas frame) by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_open) frame (strlit "ev") D Enter ltac:(cbn;auto)) as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_open) frame (strlit "cur_cont") D Enter ltac:(cbn;auto)) as Cur.
destruct(heap_message_record_layout frame done_ parent (n2w 0)msg ret (path_mapped _ _ _ _ Map Enter) A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Record & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(path_code _ _ C _ _ Enter)FA Run)
as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(frame_open_link frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run) as(c & r & prev & _ & Ec & Rc & _ & _ & Tag & _).
rewrite Active in Ec;injection Ec as <-;rewrite Record in Rc;injection Rc as <-.
assert(Pub:singleton_root u ev rec) by(exact(singleton_root_frame done_ u ev rec OutData (conj Active(conj Record Tag)))).
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
reservoir_tag_separate en ev rec /\depth_tag_actions en ev rec).
{ intros en Edge Eq;pose proof(singleton_root_frame u en ev rec Eq Pub) as Root;split.
- apply(published_message_misses_reservoir_tag en ev rec msg (path_mapped _ _ _ _ Mu Edge) Root Cells);[|exact Away].
unfold gas_cell;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:guest_arenas done_)by exact(open_preserves_arenas frame done_ _ (path_mapped _ _ _ _ Map Enter) A Run Logic.I).
assert(Entry:guest_arenas en).
{ unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached Qz1e.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(empty_local_root_actions input ctxt s0 k en lower D Setters ltac:(pose proof(exit_inside _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn [snd];lia)) ev rec msg);try assumption.
2:{ unfold gas_cell;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(singleton_root_frame s z ev rec Same (normal_prepare_actions u s ev rec Mu Pub Gap Cells Foot Prep)) as(E & R & K).
destruct(stored_word z x _ _ _ _ (gas_address_eval z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_) Store) as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold singleton_root;rewrite G;split;[exact E|split;[exact R|]].
unfold gas_cell;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qz30a7.

Module Qz30a8.
Import Qz30a5.
Import Qz308a Qz30a6.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz610 Qz4e8 Qz611.
Import Qz61a Qz36d Qz51 Qz50 Qz10.
Import Parameters.
Import Qze3 Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz771 Qz6f8 Qz5d5 Qz5f7 Qz450 Qz63 Qz8ad.
Import Qzd07 Qze43 Qz3b4.
Import Qz6b4 Qz60f Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz1731 Qzd4 Qzde Qz2ec.
Import Qz1732 Qz1fe6 Qz18b3 Qz308c Qz2cff.
Theorem prepared_ordered_logs_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
lower<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\fresh_logs_above x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(timed_snapshot_tick start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg lower Map
(paired_earlier_constructors start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(paired_message_arenas start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:guest_arenas frame)by(unfold guest_arenas,arena_pointers in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call
(function_body guestFn_frame_open)frame (strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call
(function_body guestFn_frame_open)frame (strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(heap_message_record_layout frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(frame_open_places_fresh_log_buffer frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply frame_address;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(open_preserves_arenas frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(frame_open_record_order frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:scratch_order(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:fresh_logs_above done_ ev a).
{ apply(fresh_logs_separate_cell done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:fresh_logs_above u ev a).
{ apply(fresh_log_fields_memory_frame done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:fresh_logs_above s ev a).
{ refine(returning_preparation_keeps_fresh_logs u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached Qz1e.entry_call start depth_prepare en).
{ eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:gas_cell en ev 112=panSem.Word msg).
{ unfold gas_cell;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:fresh_logs_above en ev a).
{ apply(fresh_log_fields_memory_frame u en ev a Layout FromOpen);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact DoneArena).
assert(EnOrder:scratch_order(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached Qz1e.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(depth_prepare_outcome_keeps_log_cell en result ev msg value cell Men Ev Message Cells Extent _ _
(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(pose proof(exit_inside _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn [snd];lia)) ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite frame_address by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0073.Qz1732.preparation_keeps_key_when_returning u s (strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0073.Qz1732.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0073.Qz1732.preparation_keeps_key_when_returning u s (strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0073.Qz1732.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(stored_word z x (gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot"))
(rec+n2w 24)%w w (gas_address_eval z _ rec 24 Curz)Snapshot Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:fresh_logs_above x ev a).
{ apply(fresh_log_fields_memory_frame s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by lia;lia. }
exact After.
Qed.

Theorem prepared_fresh_log_outcomes_exited input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
lower<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
fresh_logs_above x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(prepared_ordered_logs_exited input ctxt s0 k x lower D Prior Saved Setters Rows Low At)
as(ev & rec & E & C & Fr & Floor & Gap & l & data & Older & Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room.
rewrite frame_address in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_address by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz30a8.

Module Qz30a9.
Import Qz3088.
Import Qz1fe6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qz308c Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz308c Qzde Qz1fc6 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz1da Qz36d Qz17a Qz55 Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8af Qz18b1 Qz18ae Qzd04 Qz18b3 Qz308c Qzde Qz1fc6 Qz1e Qz18 Qz3 Qz5 Qz81 Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz1da Qz36d Qz17a Qz55 Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz2ac Qz4a Qz150a Qz1fd9 Qz1bd8.
Open Scope N_scope.
Import Qz1fc7 Qz1fd9.
Import Qz61d Qz76 Qze34 Qz8b1 Qz897 Qz896 Qz8af Qzd0d Qz63 Qz8f2 Qzde Qz1f55 Qzd0e Qz2c2 Qz4e8 Qz1732 Qz899.
Example opening_arena_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.


Import Qz1fc7 Qz1ff6 Qz3089.
Definition return_depth_field_authorizations {F}(field:word 64->word 64->Prop)(start:state 64 F) lower:=forall prep en ev rec msg,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall a,a=(ev+n2w 112)%w \/field ev a ->authorization_word_sites en msg a).

Definition return_depth_operand_authorizations {F}:=@return_depth_field_authorizations F operand_stack_field.
Definition return_depth_buffer_authorizations {F}:=@return_depth_field_authorizations F buffer_header_field.

Theorem return_guarded_depth_fields input ctxt s0 k lower (field:word 64->word 64->Prop):
(forall ev a,field ev a ->prepared_layout_field ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations field start lower ->
forall s en fin ev rec v,
reached Qz1e.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(path_clock_bound _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Cut))) V Ext)as Auth.
assert(Init:Qze7b.word_locals start).
{ change(Qze7b.word_locals s0);eapply declarations_keep_word_locals;[exact D|apply wl_empty]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(prepared_layout_offset _ _ (Class ev a Field))as(i & Fits & ->);rewrite frame_slot_offset by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(prepared_layout_offset _ _ (Class ev a Field))as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(depth_prepare_layout_field en fin ev msg v a Me A V Cells Fr Ext (Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(reached_word_locals Qz1e.entry_call start p x (proj1 M) eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
+ pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.

Theorem return_guarded_depth_operands input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_operand_authorizations start lower ->depth_operand_fields start lower.
Proof. exact(return_guarded_depth_fields input ctxt s0 k lower operand_stack_field (fun ev a H=>or_introl H)). Qed.
Definition return_preparation_field_sites {F}(start:state 64 F) lower:=forall prep en ev rec msg,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
forall a,a=(ev+n2w 112)%w \/prepared_layout_field ev a ->nonhash_preparation_sites en msg a.

Theorem return_preparation_field_authorizations input ctxt s0 k lower field:
(forall ev a,field ev a ->prepared_layout_field ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
return_preparation_field_sites start lower ->return_depth_field_authorizations field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/prepared_layout_field ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo & Hi & Al) & Ev & _).
assert(Off:exists i,List.In i [112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(prepared_layout_offset _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,frame_slot_offset by(cbn in Off;intuition lia);lia).
apply(descendant_write_separation deleg_body entry b (set_locals ls(dec_clock s)) addr
(entry_reached _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (path_code _ _ (proj1 M) _ _ Hit) depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(delegation_nonhash_footprint input ctxt s0 k entry ev addr D At (eq_trans G Active) High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(delegation_cases g SelG)as[->|[->|Other]].
+ exact(heap_table_constructor_writes start u q xs body loc sh addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit) Here E High).
+ exact(delegation_nibble_writes input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+ exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem return_prepared_authorization_fields input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
return_authorizations start lower ->return_preparation_field_sites start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:active_child en ev)by(unfold active_child;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:handler_frame_cells ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(frame_record_slot_domain en ev Me Record i ltac:(lia) Align)]. }
assert(Off:exists i,List.In i [112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(prepared_layout_offset _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & ->).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Root Time Depth Same Exit) At Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Root Time Same)
Active (proj1 Record) Cells Msg Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(cursor_order_for start en rec _ (proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End Qz30a9.

Module Qz30aa.
Import Qz3089 Qz3088 Qz30a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4e8 Qzab0 Qz1fd9 Qz450 Qz150a Qz4a Qz8b1 Qz23 Qz18 Qz2ac Qz5d5 Qz1f55 Qz1ff6 Qz1fe6 Qze3 Qz5 Qz1bd8 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem return_receipt_packet_authorizations input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
return_authorizations start lower ->return_depth_field_authorizations (fun ev a=>a=(ev+n2w 136)%w) start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:active_child en ev)by(unfold active_child;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:handler_frame_cells ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(frame_record_slot_domain en ev Me Record i ltac:(lia) Align)]. }
assert(Off:exists i,List.In i [112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i & Off & ->).
apply(descendant_write_separation deleg_body entry b _ _ (entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(empty_local_delegation_frame input ctxt s0 k en entry ev msg _ D (Raw prep en Root Time Depth Same Exit) At Deleg
(preparation_depth_arenas start prep en lower M (declaration_base _ _ _ D) U P Root Time Same)
Active (proj1 Record) Cells Msg Ext _ _ _).
- rewrite frame_slot_offset by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(cursor_order_for start en rec _ (proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite frame_slot_offset by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End Qz30aa.

Module Qz30ab.
Import Qz3089 Qz3088 Qz30a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz63 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qz308c Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.


(* The depth_prepare helper calls keep the deletion handle ev+136 (callback of depth_prepare_outcome_keeps_log_cell). *)
Theorem return_depth_handle_outcome input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
forall prep en ev rec,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
(exists rv fin,evaluate(depth_prepare,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
depth_prepare_outcome_cells en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite frame_slot_offset by lia;reflexivity).
assert(Away:forall i,List.In i [48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,frame_slot_offset in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
table_writes_separate b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(initialized_delegation_word input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite frame_slot_offset by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold depth_helper in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(run_memory_cell body(set_locals ls(dec_clock x))a (path_code _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached depth_prepare en dispatch_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:gas_cell x ev 112=panSem.Word msg).
{ apply(original_dispatch_message en x ev msg site args C V);try assumption.
apply(authorization_message_cell en ev msg Me A Cells V Ext (proj1 Fr)).
intros; eapply Delegate;try eassumption;now left. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
pose proof(opened_record_order_at_dispatch start prep en entry lower ev rec a M (declaration_base _ _ _ D) U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv & fin & Run & Cut);pose proof(finished_inside _ _ _ _ _ _ _ _ Run R Body);lia).
exact(dispatch_exact_offsets_from_accounts input ctxt s0 k entry ev msg a r z D Global (eq_trans G A) Cells Msg Ext Floor Away
(bitmap_order_frames_cell entry a _ (path_mapped _ _ _ _ Me R) Ord)
(reusable_dispatch_setter_frame input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r (lower+1) a Setters Global Body Good End))Body Good).
Qed.
End Qz30ab.

Module Qz30ac.
Import Qz3089 Qz3088 Qz30a9 Qz30ab Qz30a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz188e Qzd4 Qz3 Qz4e8 Qz60f Qz1731 Qz2ec Qz450 Qz318 Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz172f Qz1376 Qz8b1 Qz23 Qz319 Qz2db Qze35 Qz18a0 Qz3de Qz18 Qz186f Qz1da Qz89b Qz771 Qz36d Qz1b5d Qz718 Qz6b4 Qz171a Qz5be Qz136c Qz2ac Qz5d5 Qz8ae Qz10 Qz7c1 Qz3d2 Qze34 Qz1980 Qz1fe6 Qz2cff Qz197f Qz18b3 Qz308c Qz81 Qz55 Qz1646 Qze43 Qz321 Qz18ad Qz2ea Qz3b4 Qz1c60 Qze3 Qz5 Qz1e Qzc Qz1732 Qz63.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* depth_prepare keeps the full packet of the opened frame whose owned cells are the handles or log-field cells above the cut. *)
Theorem return_receipt_prepare_keeps_packet input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->
forall prep en fin ev rec cut v,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->fresh_logs_above en ev cut ->guest_arenas en ->scratch_order(w2n cut)(globals en) ->
full_packet en ev rec ->
(forall a,owned_packet_cell en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->full_packet fin ev rec /\(forall a,owned_packet_cell fin ev a ->owned_packet_cell en ev a) /\
memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(initialized_preparation_field input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:active_child en ev)by(unfold active_child in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(return_depth_handle_outcome input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(mapped_preserved _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,owned_packet_cell en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a /\w2n a<w2n ev+192 /\depth_prepare_outcome_cells en a).
{ destruct(Where a O)as[->|[->|(Hi & Lo)]].
- rewrite frame_slot_offset by lia;split;[lia|split;[lia|]].
apply(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit)))) ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite frame_slot_offset by lia;lia|right;reflexivity].
- rewrite frame_slot_offset by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(empty_local_log_outcomes input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same (ex_intro _ v(ex_intro _ fin(conj Run Exit)))) ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc & Bl & Calls).
exact(depth_prepare_outcome_keeps_log_cell en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:owned_packet_cell en ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(owned_cell_transfer en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(full_packet_frame en fin ev rec Pk(mapped_addrs en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks & Pure & No).
exact(resuming_marked_heap_floor depth_prepare en fin low _ C Marks Pure No L Run I).
Qed.

(* The whole preparation block keeps the opened frame's full packet (it writes only through depth_prepare). *)
Theorem return_receipt_preparation_keeps_packet input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->
forall prep s ev rec cut,
reached Qz1e.entry_call start preparation prep ->lower<=clock prep ->active_child prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->
(forall en,reached preparation prep depth_prepare en ->memory_globals en=memory_globals prep ->
fresh_logs_above en ev cut /\guest_arenas en /\scratch_order(w2n cut)(globals en)) ->
full_packet prep ev rec ->
(forall a,owned_packet_cell prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(preparation,prep)=(None,s) ->lower<=clock s ->full_packet s ev rec /\(forall a,owned_packet_cell s ev a ->owned_packet_cell prep ev a) /\
memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(mapped_preserved _ _ _ _ Run Mp)as Ms.
destruct(Qz10.source_work_total statement_steps preparation prep)as(cost & Work).
destruct(normal_preparation_mapped_trace prep s cost(proj1 Mp)Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- destruct(packet_mg_transfer prep s ev rec Same Mp Ms Pk)as(A & B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(packet_mg_transfer prep en ev rec In Mp Men Pk)as(Pen & Oen).
destruct(Hyp en Visit In)as(Fresh & Arena & Order).
destruct(return_receipt_prepare_keeps_packet input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value
Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz & Oz & Kz).
pose proof(mapped_preserved _ _ _ _ Call Men)as Mz.
destruct(packet_mg_transfer z s ev rec Out Mz Ms Pz)as(Ps & Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.

(* The root launch tail carries the opened frame's full packet, its placement, and the log handle. *)
Theorem return_receipt_launch_tail_packet input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_field_authorizations(fun ev a=>a=(ev+n2w 136)%w)start lower ->
return_authorizations start lower ->depth_operand_fields start lower ->
lower+1<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\full_packet x ev rec /\
(forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n ev)) /\
bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(timed_snapshot start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(timed_root_message start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(process_message_extent start proc msg(lower+1)Map
(paired_earlier_constructors start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(paired_message_arenas start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:guest_arenas frame)by(unfold guest_arenas,arena_pointers in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call
(function_body guestFn_frame_open)frame (strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call
(function_body guestFn_frame_open)frame (strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call
(function_body guestFn_frame_open)frame (strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(heap_message_record_layout frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:frame_arena frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(open_returns_record frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply frame_address;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(open_preserves_arenas frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(frame_open_record_order frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:scratch_order(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(frame_open_places_fresh_log_buffer frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
assert(StartLogs:fresh_logs_above done_ ev a).
{ apply(fresh_logs_separate_cell done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:fresh_logs_above u ev a).
{ apply(fresh_log_fields_memory_frame done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(mapped_preserved _ _ _ _ Run Mf)as Md.
assert(EmptyDone:empty_word done_).
{ pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e & Ee).
exists e;rewrite <-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(installed_full_packet input ctxt s0 k frame done_ (n2w 0) msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & _ & Full).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
pose proof(Full ltac:(destruct Layout as(_ & Roof & _);lia))as Pd.
destruct(frame_open_where input ctxt s0 k frame done_ (n2w 0) msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & Where).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(frame_open_placement frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)
as(child & rec' & l & Ret' & Cur' & L88 & Pl).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(packet_mg_transfer done_ u ev rec OutData Md Mu Pd)as(Pu & Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached Qz1e.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:active_child u ev)by(unfold active_child;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
fresh_logs_above en ev a /\guest_arenas en /\scratch_order(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold guest_arenas,arena_pointers in *;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(fresh_log_fields_memory_frame u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,owned_packet_cell u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c /\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo & Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(return_receipt_preparation_keeps_packet input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia) ActU CurU Layout Gap
Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps & Os & K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:operand_stack_field ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(source_work_total statement_steps preparation u)as(jj & W).
destruct(normal_preparation_mapped_trace u s jj(proj1 Mu) Prep W)
as[(Eq & _)|(en & fin & v & cost & C' & SameE & Body & Grade & End & _ & _ & Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz & _ & _ & _ & _ & _ & Cz & _).
split;[rewrite <-Cz;exact(proj1 Mx)|rewrite <-Dz;exact(proj2 Mx)]. }
assert(Sz:memory_globals z=memory_globals s)by exact Same.
destruct(packet_mg_transfer s z ev rec Sz Ms Mz Ps)as(Pz & Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0073.Qz1732.preparation_keeps_key_when_returning u s (strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0073.Qz1732.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0073.Qz1732.preparation_keeps_key_when_returning u s (strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0073.Qz1732.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,owned_packet_cell z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c /\w2n c<w2n ev))
by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(snapshot_packet z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px & Ox & Kx).
destruct(snapshot_store_effect z x rec w Curz Snapshot Store)as(Gx & _).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)
by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+ intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-(F8 8(or_introl eq_refl));exact B8|rewrite <-(F8 232(or_intror eq_refl));exact B232].
+ unfold gas_cell in *;rewrite F88;exact L88.
Qed.
End Qz30ac.

Module Qz30ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz318 Qz8c Qz1af Qz44a Qze78 Qz67 Qz18bd Qz3dc Qze1 Qz31e Qz81 Qz330 Qz5.

Import extra.
Import Qz1ece Qze5e Qze9 Qze5f.
Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.


Local Lemma zero_test_entry {F}(s:state 64 F) body ls rt:
code s=guest_table ->
Qz81.entry_call (set_var(strlit "v")zero_value s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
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
- match goal with En:Qz81.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & _)end.
pose proof(excluded_reach move_site dispatch_name Closed (function_body guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")zero_value s))) site caller C eq_refl Within)as Bad;congruence.
- match goal with En:Qz81.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & Arg)end.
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
End Qz30ad.

Module Qz30ae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.

Open Scope N_scope.

Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.

Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Qz1ecf.
(* The transfer frame of a busy root prologue at one cut. The cut is tested at the
   launch x and at the exit fin of the prologue. *)
Definition timed_transfer_sites {F}(start:state 64 F)(cut:N):=
forall x en r fin ev rec msg,
cut<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
reached Qz1e.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->prologue_exit r ->cut<=clock fin ->
gas_cell en ev 112=Word msg ->~quiet_transfer en msg ->
transfer_above_cursor en.

Lemma timed_transfer_sites_up {F}(start:state 64 F) low high:low<=high ->timed_transfer_sites start low ->timed_transfer_sites start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End Qz30ae.

Module Qz30af.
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
Import Qz1372 Qz21b1 Qz21b3 Qzd4 Qz3 Qz17c Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz1376 Qz8b1 Qz3de Qz473 Qz18 Qz136c Qz2ac Qz18bd Qz3dc Qz197f Qz1894 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz18a1 Qz18ac Qz3db Qze63 Qz159.
Import Qz8b8 Qz18a0.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem timed_starter_packet input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
forall r z,evaluate(prologue,en)=(r,z) ->finish_or_error r ->clock t<=clock z ->
forall a,owned_packet_cell s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
fresh_logs_above s ev cut ->scratchStart<=w2n cut ->starter_log t ev /\
full_packet t ev rec /\(forall a,owned_packet_cell t ev a ->owned_packet_cell s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:memory_globals en=memory_globals s)by(unfold memory_globals;rewrite Mem,Glo;reflexivity).
destruct(q_transfer s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_frame_keys st u ev rec err rv [strlit "heap_ptr"] heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
pose proof(reached_return_time _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,handler_outside ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(mapped_preserved _ _ _ _ B Men)as Mz.
pose proof(mapped_preserved _ _ _ _ Run Ms)as Mt.
destruct(prologue_keeps_packet input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R])) B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,heap_ptr_at z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->handler_outside ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,owned_packet_cell z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(cell_handler_outside z ev rec hp a(full_pair z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(full_packet_frame z t ev rec Pz(mapped_addrs z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(owned_cell_transfer z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:fresh_logs_above en ev cut).
{ unfold fresh_logs_above,gas_cell;rewrite Mem;exact Fresh. }
destruct(prologue_starter input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Move a (or_introl(Oen a A))) Fen High B Flow)
as(l & data & Lo & Buf & Header & Slot & Data & Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i [0;16] ->gas_cell t l i=gas_cell z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold gas_cell;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End Qz30af.

Module Qz30b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz188e Qzd4 Qz3 Qz4e8 Qz60f Qz1731 Qz2ec Qz450 Qz318 Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz172f Qz1376 Qz8b1 Qz23 Qz319 Qz2db Qze35 Qz18a0 Qz3de Qz18 Qz186f Qz1da Qz89b Qz771 Qz36d Qz1b5d Qz718 Qz6b4 Qz171a Qz5be Qz136c Qz2ac Qz5d5 Qz8ae Qz10 Qz7c1 Qz3d2 Qze34 Qz1980 Qz1fe6 Qz2cff Qz197f Qz18b3 Qz81 Qz55 Qz1646 Qze43 Qz321 Qz18ad Qz2ea Qz3b4 Qz1c60 Qze3 Qz5 Qz1e Qzc Qz1732 Qz63.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* depth_prepare keeps the full packet of the opened frame whose owned cells are the handles or log-field cells above the cut. *)



(* The whole preparation block keeps the opened frame's full packet (it writes only through depth_prepare). *)



(* The root launch tail carries the opened frame's full packet, its placement, and the log handle. *)
End Qz30b0.

Module Qz30b1.
Import Qz308a Qz30a7 Qz30a8 Qz308b Qz30aa Qz30ac Qz30a9.
Import Qz1f53 Qz8b3.
Import Qz1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qz308c Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import panLang.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz308c Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz3e4 Qz17c Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz1024 Qz1218 Qz378 Qz473 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a Qz4a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f Qz1f3e.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz30ad.
Import Qz30ae.
Local Opaque evaluate guest_table guestAst.
Theorem root_transfer_high_timed_exited input ctxt s0 k cut x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start cut ->saved_pair_words Qz1e.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz1e.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(gas_cell en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(prologue_domains en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _ (quiet_excludes_move_ether en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
Qed.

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
Import SourceSemantics.
Import Parameters.
Import Qz1f4f Qz21b4 Qz21b1 Qzd4 Qz3 Qz17c Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz1376 Qz8b1 Qz23 Qz11ff Qz3de Qz18 Qz1da Qz136c Qz2ac Qz5d5 Qz1980 Qz18bd Qz3dc Qze1 Qz18b3 Qz308c Qz1870 Qz81 Qz54 Qz55 Qz165f Qz321 Qz18ad Qz5 Qz1e Qz1732 Qz173 Qz8f.
Import Qze3 Qz30af Qz30b0 Qz1ff6 Qz1fc7 Qz473 Qz1fe6 Qz1f3e Qz1ecd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz30ae.
Local Opaque evaluate guest_table guestAst.
Theorem timed_call_starter_timed_exited input ctxt s0 k x y ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start process_launch_tail x ->
evaluate(Qz321.start_call,x)=(None,y) ->
empty_word x ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet x ev rec ->
(forall a,owned_packet_cell x ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell x ev a ->w2n rec<=w2n a) ->
unpaired_releases_from Qz1e.entry_call start cut ->saved_pair_words Qz1e.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock y ->
fresh_logs_above x ev (rec+n2w 103)%w ->starter_log y ev /\
full_packet y ev rec /\(forall a,owned_packet_cell y ev a ->owned_packet_cell x ev a) /\
memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w /\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w /\
memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(mapped_preserved _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(normal_call_has_clock _ _ _ _ _ Call)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & [= <-] & L & Body & _ & ->).
destruct(Qz11ff.fs_lookup)as(ps & Fn).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(En:Qz81.entry_call x(strlit "frame_start")[](function_body guestFn_frame_start)ls sh).
{ exists [];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached Qz1e.entry_call start (function_body guestFn_frame_start) entry).
{ refine(reached_child _ _ Qz321.start_call x _ _ _ (called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:memory_globals entry=memory_globals x)by reflexivity.
destruct(packet_mg_transfer x entry ev rec MG Mx Men Pk)as(Pen & Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall r z,evaluate(prologue,en)=(r,z) ->finish_or_error r ->clock last<=clock z ->
forall a,owned_packet_cell entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(root_transfer_high_timed_exited input ctxt s0 k cut x en r z ev rec D U P Se Auth
Sites (N.le_trans _ _ _ Time Le) At Act Cur
(reached_trans _ _ _ _ _ _ Act2 Here) Frame Run Good (N.le_trans _ _ _ Time Z) a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(timed_starter_packet input ctxt s0 k entry last ev rec ret (rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) Move Body Fresh High)
as(Log & Pl & Ol & K8 & K232 & K88).
split;[exact Log|].
pose proof(mapped_preserved _ _ _ _ Body Men)as Ml.
destruct(packet_mg_transfer last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py & Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem timed_driver_packet_fields_timed_exited input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
timed_transfer_sites start (lower+1) ->
reached Qz1e.entry_call start driver head ->lower+1<=clock head ->
beacon_packet_fields head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(completed_authorizations_up start lower (lower+1) ltac:(lia) Rows))as Auth.
pose proof(return_receipt_packet_authorizations input ctxt s0 k lower D U P (proj2 Rows))as Auth136.
pose proof(return_prepared_authorization_fields input ctxt s0 k lower D U P (proj2 Rows))as Fields.
pose proof(return_guarded_depth_operands input ctxt s0 k lower D U P Setters
(return_preparation_field_authorizations input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain _ _ _ D)]).
destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & Cl & Cy & Xt & Call & End).
assert(Cx:=path_code _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold active_child in Ev;rewrite Eq in Ev,Cur.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz321.start_call,x) Cx eq_refl _ _ Call)in Ev.
rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz321.start_call,x) Cx eq_refl _ _ Call)in Cur.
destruct(return_receipt_launch_tail_packet input ctxt s0 k x lower D U P Setters Auth136 (proj2 Rows) OpF ltac:(lia) Xt)
as(ev' & rec' & l & Evx & Curx & Fr & Rlow & Gap & Px & Where & Pl & L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,owned_packet_cell x ev a ->scratchStart<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,owned_packet_cell x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)
by(intros a A;destruct(Where a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(prepared_ordered_logs_exited input ctxt s0 k x (lower+1) D U P (setter_tables_next _ _ Setters) Auth ltac:(lia) Xt)
as(e & r & E & R & _ & _ & _ & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Bound:forall a,owned_packet_cell x ev a ->w2n rec<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(mapped_preserved _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(timed_call_starter_timed_exited input ctxt s0 k x y ev rec (lower+1) D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound
U P (setter_tables_next _ _ Setters) Auth Sites ltac:(lia) Fresh)
as((q & data & Above & _ & _ & Handle & Ptr & Cap) & Py & Oy & K8 & K232 & K88).
destruct(packet_mg_transfer y head ev rec End My Mh Py)as(Ph & Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:gas_cell head ev 88=panSem.Word l)by(unfold gas_cell in *;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj (fun a A=>Scr a(Oy a(Oh a A))) _)))).
- intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-K8,<-Mhy;exact B8|rewrite <-K232,<-Mhy;exact B232].
- unfold gas_cell in *;rewrite Mhy in Slot |- *.
rewrite Handle in Slot;injection Slot as <-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as <-;exact Above].
Qed.
End Qz30b1.

Module Qz30b2.
Import Qz30a9.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1881 Qz1874 Qz60b Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz60f Qz189a Qz771 Qz36e Qz49f Qz329 Qz328 Qze6f Qz173 Qz4a Qz8c Qz18 Qz2c2 Qz3d2 Qze34 Qz2ac Qz32b Qz50 Qz51.

Import Qz18ae Qz18b3 Qz308c Qz127b Qz198d Qz12c1 Qz18a3 Qz18a4 Qz2 Qz186f Qz31e Qz618 Qz2b42 Qz6f8 ProtectedGlobal Qz2b5 Qz3b8 Qzc Qz10 Qz36d.
Theorem return_guarded_launch_buffer input ctxt s0 k lower x ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_buffer_authorizations start lower ->
reached Qz1e.entry_call start process_launch_tail x ->active_child x ev ->lower<=clock x ->
placed_frame_buffer x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_snapshot start x (proj1 M) Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(timed_preparation_origin start post (proj1 M) Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached Qz1e.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(initialized_preparation_buffer input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & rec & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Buf).
pose proof(normal_preparation_keys s post(path_code _ _ (proj1 M) _ _ Site)Run)as Keys.
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold active_child in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ rec 24 Cz) (Snap:eval z (Var Local(strlit "snapshot"))=_) Store)as(_ & _ & Keep).
assert(Bpost:placed_frame_buffer post child).
{ destruct(source_work_total statement_steps preparation s)as(j & W).
destruct(normal_preparation_mapped_trace s post j(path_code _ _ (proj1 M) _ _ Site) Run W)
as[(Same & _)|(en & last & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
- exact(buffer_data_transfer s post child Same Buf).
- apply(buffer_data_transfer last post child End).
apply(buffer_fields_transfer en last child).
+ exact(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor en last _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site Inside)) Body).
+ intros i I;apply(return_guarded_depth_fields input ctxt s0 k lower buffer_header_field (fun ev a H=>or_intror H)
D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
* pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Run Body);lia.
* exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+ exact(buffer_data_transfer s en child Same Buf). }
apply(buffer_fields_transfer z x child);[now rewrite G| |exact(buffer_data_transfer post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
unfold buffer_offset in I;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz30b2.

Module Qz30b3.
Import Qz308a Qz30a7 Qz30a8 Qz30a9 Qz30b2.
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

Import Qz1ff2 Qzd4 Qz3 Qz17c Qz4e8 Qz60f Qz1218 Qz326 Qz2ec Qz3c9 Qz1898 Qz3e4 Qz172e Qz4a Qz3e3 Qz172f Qz8b1 Qz127b Qz23 Qz1ed0 Qz1fee Qze5c Qz1bea Qz1ff0 Qz3de Qz473 Qz18 Qz186f Qz1da Qz197a Qz36d Qz171a Qz2ac Qz5d5 Qz10 Qz3d2 Qz616 Qz1fe8 Qz1fe6 Qz18bd Qz3dc Qz1b5f Qz1ecd Qz12d3 Qzd78 Qze5f Qze1 Qz18b3 Qz308c Qz1870 Qz81 Qz54 Qz165f Qz321 Qz18ad Qz60b Qze3 Qz5 Qz1e Qzc Qz12c1 Qz8b3 Qz1b61 Qz18ac Qze63 Qz1732 Qz1871 Qz173 Qz8f Qz60e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz30ae.
Local Opaque evaluate guest_table guestAst.
Theorem payment_root_at_timed_exited input ctxt initial k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->exited_authorizations start lower ->
timed_transfer_sites start lower ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
forall s,lower<=clock s+1 ->reached Qz1e.entry_call start driver_body s ->root_structure s.
Proof.
intros D start Setters Auth Sites U P.
apply(timed_launch_with_returning_prologue input ctxt initial k lower D).
- intros x Time At;exact(prepared_message_root_exited input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:singleton_root en ev rec)by(change(singleton_root(state_frame en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;destruct Record as(_ & Room & _);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
+ destruct(prologue_active_globals en fin r (path_code _ _ C0 _ _ Site) Run)as[Ev Cur].
destruct Re as(E & C & T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold gas_cell;rewrite(initialized_quiet_prologue_cell input ctxt initial k en ev msg (rec+n2w 16)%w r fin
D Site E Record ltac:(lia) ltac:(left;lia) Ptr Quiet Run End);exact T.
+ destruct(prepared_fresh_log_outcomes_exited input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e & cursor & E & R & Fresh).
rewrite(proj1 Root)in E;injection E as <-;rewrite(proj1(proj2 Root))in R;injection R as <-.
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(prologue_return_from_move input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _ (modexp_division_frame (rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem payment_prologue_fields_timed_exited input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start cut ->saved_pair_words Qz1e.entry_call start cut ->
setter_tables_from start(cut+1) ->exited_authorizations start cut ->
timed_transfer_sites start cut ->
cut<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz1e.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
precompile_observed_cell_bf ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(gas_cell en ev 112)as[msg]eqn:Ptr;destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
- exact(initialized_quiet_prologue_observed_bf input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P Setters Auth Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(startup_prologue_record_word input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:scratch_order(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz1218.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_bf input ctxt s0 k site y args ls rt ev a o z D
(Qze3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good).
Qed.
Theorem payment_root_placement_timed_exited input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
depth_operand_fields start lower ->setter_tables_from start(lower+1+1) ->exited_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
forall head,reached Qz1e.entry_call start driver head ->lower+1<=clock head ->root_operand_placement head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
apply(root_placement_from_fields1 input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(source_work_total statement_steps preparation s)as(j & W).
destruct(normal_preparation_mapped_trace s t j(path_code _ _ (proj1 M) _ _ Site) Run W)
as[(Eq & _)|(en & fin & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
+ now rewrite(f_equal fst Eq:memory t=memory s).
+ destruct(preparation_record_layout input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(child & rec & Ev & Fr & Cur & Lo & Gap).
unfold active_child in E,Ev;rewrite Ev in E;injection E as <-.
assert(Cut:lower<=clock fin)by(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P At ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D At ltac:(cbn;auto))as Empty.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 Mx);apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(operand_stack_field_offset ev rec a Fr Gap A))as Outside.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(classic(quiet_system_message x ev))as[Q|B].
+ exact(proj2(quiet_start_table_words en last ev rec ret Mx Empty E Cur Fr Gap Q Body) a Outside).
+ assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i & Ii & ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(payment_prologue_fields_timed_exited input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qze3.reached_trans _ _ _ _ _ _ At(Qze3.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem payment_root_buffer_timed_exited input ctxt s0 k lower head ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->return_depth_buffer_authorizations start lower ->exited_authorizations start (lower+1) ->
timed_transfer_sites start (lower+1) ->
reached Qz1e.entry_call start driver head ->lower+1<=clock head ->active_child head ev ->
placed_frame_buffer head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(timed_driver_startup_cutoff _ _ (proj1 M) At)as(x & y & Cl & Cy & Xt & Call & End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:active_child x ev).
{ unfold active_child in *;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz321.start_call,x)(proj1 Mx) eq_refl _ _ Call)in Active;exact Active. }
pose proof(return_guarded_launch_buffer input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P Xt ltac:(lia) E)as(rec & Fr & Cur & Lo & Gap).
pose proof(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Xt ltac:(cbn;auto))as Empty.
apply(buffer_data_transfer y head ev End).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(normal_call_has_clock _ _ _ _ _ Call)).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(placed_frame_buffer last ev).
destruct(classic(quiet_system_message x ev))as[Q|B].
- exact(quiet_start_buffer en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached process_launch_tail x (function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with (rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(buffer_fields_transfer en last ev);[exact(unchanged_frame_pointer (function_body guestFn_frame_start) en last _ (proj1 Mx) ltac:(vm_compute;reflexivity) Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:handler_outside ev rec a).
{ unfold a;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;unfold buffer_offset in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(function_body guestFn_frame_start)en prologue pen ->
state_frame pen=state_frame en ->evaluate(prologue,pen)=(rr,z) ->finish_or_error rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(payment_prologue_fields_timed_exited input ctxt s0 k(lower+1)x pen rr z ev rec a D U P (setter_tables_next _ _ Setters) Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur
(Qze3.reached_trans _ _ _ _ _ _ Xt(Qze3.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(startup_protected_cell en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End Qz30b3.

Module Qz30b4.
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
Import Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz21ab Qz1f4f Qz8b7 Qz1684 Qz3d1 Qz170d Qzd52 Qz2e5 Qz22f1 Qz247c Qz2488 Qz3068 Qz60b Qz670 Qzc08 Qz159 Qzc06.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

(* The journal may be older than every tx in the block. New arrays start
   past its end. Retained headers and arrays use the incoming gap. *)



Theorem storage_head_bounded {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb address:
let s:=initial_frames head in
root_structure s ->beacon_packet_fields head ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n tx) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
w2n log<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
forall ev rec tail,current_chain s ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End (prior & State & Floor) ev rec tail Chain.
assert(Before:forall w q,live_cache s w q ->forall b len,instance_segments q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q (proj1 Prefix) Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix) _))).
exact(cache_owns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q (proj1 Prefix) Live)as(-> & ->);exact Journal|].
split.
+ intros _ w q Live p r I b len Rel.
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+ exists address,(w2n tx),prior;refine(conj (N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k [(_ & p & r & I & Rel)|(Above & w & it & Live & Seg)] S.
* pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Rel);lia.
* pose proof(Before w it Live b len Seg);lia.
Qed.

Theorem storage_head_inherited {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb hp oldTx oldMsg address:
let s:=initial_frames head in
root_structure s ->beacon_packet_fields head ->
live_cache old ws item ->heap_ptr_at old hp ->w2n hp<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_placed s ws bs ->cache_record_gaps bs oldTx oldMsg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
w2n log<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
forall ev rec tail,current_chain s ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail).
Proof.
intros s Root Fields (top & H & _ & _ & Low & Ready) Ptr Early Prefix Place Gaps Journal End
Live ev rec tail Chain.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
pose proof Prefix as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & TF & FM & _) & _).
pose proof(receipt_cache_fresh_tx old hp bs oldTx oldMsg tx msg item Gaps
(proj2(proj2(proj2(proj2 Ready)))) Early ltac:(lia))as New.
refine(storage_head_bounded head bs pl rows n bo arr tx log buf msg fence first ws item kb address
Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(cache_regions_fit old hp ws item Low Ready b len (or_intror Seg))as(_ & _ & Fit);lia.
Qed.
End Qz30b4.

Module Qz30b5.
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
Import Qz1cfe Qz218c Qz216d Qz8b7 Qz156b Qz184e Qzd52 Qz1c51 Qz22f1 Qz306c Qz308e Qzf0d Qz670 Qzc08 Qz159 Qzddd.
Import Qz182f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma store_operand (s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op (RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(owning_heap_frame s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(cache_heap_step s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(operand_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n tx) inner B L Op Rows).
Qed.

(* Cache relocation does not change the registered inner rows. The
   growth rule works for arbitrary packet locations fixed at entry. *)
Theorem store_bundle_read (s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall r,List.In r inner ->apart_from(instance_segments item)r) ->
preserves_reservations s t bs tx msg fence first /\
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
exists post,placed_prefix t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg post /\forall hp,heap_ptr_at s hp ->cache_separation_step hp item post) ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After (RT & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep) Read.
assert(Clear:forall r,List.In r inner ->apart_from(instance_segments item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k (or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep & Next & it & Pc & New & Grow).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(H & _ & _ & _ & Tx & Fence & Msg & Bound & _).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log journal_bytes Low ltac:(vm_compute;discriminate) ltac:(lia) Loc).
- intros b len Part.
destruct RT as(h & _ & _ & _ & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(Bounds b len Part)as(Min & Size & End).
exact(Grow b len Min ltac:(lia) End (High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+ exact(Sep q I b len c k (or_introl P) Seg).
+ exact(Sep q I b len c k (or_intror(or_introl P)) Seg).
+ pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(inner_segment_span s hp q c k Rq Seg)as(Lc & Width & End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(table_address q))in Base.
assert(Apart:forall d size,instance_segments item d size ->segment_apart c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia) ltac:(lia) End Apart b len P);[right|left];assumption.
Qed.
End Qz30b5.

Module Qz30b6.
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
Import Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz156b Qz184e Qz1321 Qzed2 Qz22f1 Qz3067 Qz3068 Qz1432 Qz1981 Qz1377 Qzf0d Qz159.
Import Qz21bc Qz26ec Qz1828.
Import Qz1f4a Qzc08.
Open Scope N_scope.

(* Separation depends only on the row witnesses, even if a writer
   modified unrelated words in the block record. *)
Lemma same_rows_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Theorem storage_rows_growing {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(reserved_chain s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->apart_from(packet_allocations s p)q) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
(forall base,heap_ptr_at s base ->w2n base<=w2n b)) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live & Placed).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
assert(Same:forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more & Rt & Sub).
exact(runtime_subset t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h & H & _ & _ & Min & Ready).
exact(N.le_trans _ _ _ (proj2(proj2(cache_regions_fit s h ws item Min Ready d size (or_intror Seg))))(New h H)). }
assert(Clear:reserved_chain s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->apart_from(packet_allocations s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q (proj1 Lay) Rq (Reg q Hit) b len c k (or_introl _) Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP & (rn & Data) & Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(reusable_address_unique t top h q r Q Ready Eq);subst q.
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+ exact(Apart hp r (proj1 Lay) Rq (Reg r I) b len c k (or_introl Prev0) Seg).
+ right;exact(N.le_trans _ _ _ (ready_segments_below s hp r c k Rq Seg)(New hp (proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r (proj1 Lay) Rq (Reg r I) b len c k (or_intror _) Seg).
split;[exact Above|exists ws,item;auto].
Qed.

Theorem storage_rows_moving {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(storage_rows_growing s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move (fun a l i R _=>Rows a l i R) _).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.

Theorem storage_rows_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
(forall hp os fs hot,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws & item & Gap & Place & Cache & _) & _).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(storage_rows_moving s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_ & _ & _ & address & lo & prior & Low & R & Fl & Apart).
destruct(gap_rows s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
intros owns Own;exists owns;split;[|auto].
exact(same_rows_reservations s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns
Lay (Layout hp old fresh warm Lay) Own).
Qed.
End Qz30b6.

Module Qz30b7.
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
Import Qz21bc Qz1c09 Qz1f38 Qz21ab Qz8b7 Qz184e Qz1f4a Qz54 Qz22f1 Qz306c Qz3068 Qz30b6 Qz1981 Qz159.
Open Scope N_scope.

Definition cache_motion {F}(s t:state 64 F):Prop:=
forall hp ws item next,heap_ptr_at s hp ->live_cache s ws item ->live_cache t ws next ->
cache_separation_step hp item next.

Lemma cache_motion_witness {F}(s t:state 64 F) ws item next:
live_cache s ws item ->live_cache t ws next ->
(forall hp,heap_ptr_at s hp ->cache_separation_step hp item next) ->
cache_motion s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E & G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_ & Eq);subst j.
exact(Keep hp H).
Qed.

Lemma cache_motion_frame {F}(x a u y:state 64 F):
state_frame a=state_frame x ->state_frame y=state_frame u ->
cache_motion a u ->cache_motion x y.
Proof.
intros Entry End Move.
change(cache_motion(state_frame x)(state_frame y));rewrite <-Entry,End;exact Move.
Qed.

Theorem storage_rows_motion {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
live_cache t ws item /\cache_placed t ws bs) ->
preserves_regions s t bs tx msg fence first ->
(forall address lo inner,
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
cache_motion s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(storage_rows_moving s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws & item & Gap & Place & Cache & _) & _).
refine(cache_motion_witness s t ws item item Cache (proj1(CC ws item Cache Place Gap)) _).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End Qz30b7.

Module Qz30b8.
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
Import Qz1c09 Qz218c Qz8b7 Qz184e Qzd52 Qz30b7 Qz22f1 Qz308e Qzf0d Qz670 Qzc08.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A call which does not read storage keeps the same witness cache.
   Inner rows and runtime reservations may still change. *)
(* Preserve the cache, outer table address and requested storage floor
   together. Ordinary clients request zero and keep the tx baseline. *)
Definition storage_pin:Type:=(table_instance * (N * word 64))%type.
Definition pin_floor (tx:word 64)(tag:storage_pin):N:=N.max (w2n tx) (fst (snd tag)).

Definition pinned_bundle {F}(stamp:storage_pin)(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb (X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
runtime_tables_owning s bs tx msg fence first X /\
exists item address inner,
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
(forall b len,X b len ->forall c k,instance_segments item c k ->segment_apart b len c k) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx stamp)inner /\
(forall q,List.In q inner ->apart_from(fun b len=>X b len \/cache_regions ws item b len)q) /\ item=fst stamp /\ address=snd(snd stamp).

Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp (x:state 64 F)=>pinned_bundle stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma pin_bundle x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep).
exists (item,(0,address));split;[exact R|].
exists item,address,L;unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep (conj eq_refl eq_refl))))))).
Qed.

Lemma unpin_bundle stamp x:Pin stamp x ->Pack x /\live_cache x ws (fst stamp).
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep & Eq & _).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists (fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg & Data & Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _ (N.le_max_l _ _) (Low ptr Registered)).
Qed.

Lemma pinned_motion x y:Pack x ->(forall stamp,Pin stamp x -> Pin stamp y) ->
Pack y /\cache_motion x y.
Proof.
intros Pre Keep;destruct(pin_bundle x Pre)as(stamp & Initial).
destruct(unpin_bundle stamp y (Keep stamp Initial))as(Post & End).
split;[exact Post|].
refine(cache_motion_witness x y ws (fst stamp) (fst stamp) (proj2(unpin_bundle stamp x Initial)) End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End Qz30b8.

Module Qz30b9.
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
Import Qz1c09 Qz21ab Qz30b7 Qz30b5.
Import Qz30b8 Qz54.
Import Qz1cfe Qz218c Qz216d Qz8b7 Qz156b Qz184e Qzd52 Qz1c51 Qz22f1 Qz306c Qz308e Qzf0d Qz670 Qzc08 Qz159 Qzddd.
Import Qz182f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Pin.
Context (stamp:storage_pin).
Local Abbreviation Pack:=(pinned_bundle stamp).

Lemma pinned_operand (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op (RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep & Stable).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(owning_heap_frame s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ (conj Sep Stable)))))).
- refine(cache_heap_step s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A (conj(N.le_refl _)Cap) _ D Byte _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(operand_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx stamp) inner B L Op Rows).
Qed.

Lemma pinned_frame (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame t=state_frame s ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(pinned_operand s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(operand_heap_frame s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End Qz30b9.

Module Qz30ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz1cfe Qz20f7 Qz269e Qz21c0 Qz1f0e Qz8b7 Qz3 Qz17c Qz1 Qz1c21 Qz2ee Qz1a9 Qz480 Qzd52 Qz473 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz308e Qz30b5 Qz1576 Qz165f Qz1828 Qz5 Qzc Qz1577 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma store_bundle_frame (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame t=state_frame s ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(store_operand s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(operand_heap_frame s s t Eq);repeat split;intros;reflexivity.
Qed.

Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma launch_bundle_dispatch (s u:S) op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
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
exact(pinned_frame cacheTag t (set_locals (locals s) z) bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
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
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
as(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(runtime_tables_heap_frame entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.

Lemma refund_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path (RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y (G & D & B & K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Low).
refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End Qz30ba.

Module Qz30bb.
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
Import Qz1 Qz1a9 Qz1af Qz1b9 Qz1b3 Qz1b0 Qz8c Qz46f Qz10 Qz40 Qz1c Qz81 Qz54 Qz5 Qz470 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem history_iteration_results {F} root (start s t:state 64 F):
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc /\
eval s (gas_load(strlit "ev")0)=Some pc /\forall j,~cleanup_step s t j).
Proof.
intros C At E;destruct(step_decl_path _ _ _ _ _ _ _ _ At E) as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B) as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s)) by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left) as [(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(source_work_total statement_steps frame_dispatch_call(frame_call_state(before_selection s)pc)) as(n & N).
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) u n C Call N);
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st) in * end.
assert(Dl:has_word last(strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(source_work_total statement_steps frame_finish_select last) as(j & J);destruct(finish_skipped _ _ _ Dl Right J) as (-> & _).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0 (m & final & k & Sel & Done & _).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(frame_step_select,before_selection s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as <-.
change(has_word last (strlit "done")(n2w 1))in Done.
unfold has_word in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End Qz30bb.

Module Qz30bc.
Import Qz1b9 Qz10 Qzc.
Import Qz217a Qz15af Qz1729 Qzddd Qz159 Qze93 Qz8b7 Qz1ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1736 Qz46c Qz46d Qz1 Qz1684 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz189a Qzd52 Qz472 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz40 Qze1 Qz81 Qz54 Qz234d Qz1726 Qz5.
Import Qz30bb Qz1b9 Qz46f Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Give each edge the actual enabled head and the local clock cutoff.
   Finishing the root cannot reach another enabled iteration. *)
Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=beacon_live bs pl rows n bo arr tx log buf address msg fence first low.

(* Even a state-dependent early exit or stack underflow keeps the old
   heap and the journal globals. No new storage address is registered. *)
Lemma history_floor_priced (a out:state 64 F) (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped a ->driver_stack_placed a ->priced_stack_at a op ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M (ev & rec & Fe & Small & Gap & Stack) Price Fetch Call LiveA.
pose proof LiveA as(_ & (_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & Hp & Al & Hi & _) & _) & _).
destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_ & K & W).
pose proof(priced_dispatch_counters a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(floored_live_heap a out hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first low LiveA _
(J Qz1ba.journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto))
(J (strlit "journal_cap") ltac:(cbn;tauto)) Before After).
constructor;[exact Hp|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.

Definition history_dispatch_result {G}(x y u:state 64 G) pc :=
y=leave_dispatch(dec_clock x)u pc /\
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock x)y j.

Definition history_floor_edges :=
forall x y,live_history Live head x ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,cleanup_step(dec_clock x)y j ->P y) /\
(forall pc u,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->
state_frame y=state_frame u ->lower<clock u ->history_dispatch_result x y u pc ->P a -> ~rollback_priced_dispatch a ->
forall op:word 8,eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
driver_stack_placed a -> ~priced_stack_at a op ->P u).

Theorem history_floor_prefix:
mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->P head ->(forall a,Live a ->driver_stack_placed a) ->history_floor_edges ->
forall z,live_history Live head z ->enters_loop frame_guard z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head (initial_frames head) eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx (Ly On) IH)as(Child & Dispatch).
destruct(Qz2e5.frame_loop_enter x Enabled)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(history_iteration_results driver head _ _ (path_code _ _ (proj1 M) _ _ At)At Run)
as[(mid & fin & Site & Sel & Done & E & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ destruct(source_work_total statement_steps frame_finish_select mid)as(j & W).
apply(Child (12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+ set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first low Before After a out
(path_mapped _ _ _ _ M Site) Body Pa).
intro Miss.
destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Stack:driver_stack_placed a).
{ destruct(Placed x Lx)as(ev & rec & Fr & Small & Gap & S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(startup_stack_data x a ev rec eq_refl S)))). }
destruct(classic(priced_stack_at a op))as[Price|Rest].
* exact(history_floor_priced a out op Before After (path_mapped _ _ _ _ M Site) Stack Price Fetch Body Pa).
* exact(Dispatch pc out Site Body eq_refl Time (conj eq_refl(conj Pc NC)) Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End Qz30bc.

Module Qz30bd.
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
Import Qzd65 Qzdef Qz1e51 Qz1ef9 Qz1682 Qz20d6 Qz2170 Qz2151 Qzd54 Qz8b7 Qzd4 Qz17c Qz1386 Qz1a9 Qzde Qz32a Qz152b Qz152c Qz1aac Qz1aad Qzd52 Qz876 Qz1c74 Qz1321 Qz18 Qz2ac Qz1390 Qze93 Qz81 Qz22f0 Qz3068 Qz30b6 Qz1981 Qz1377 Qzf0d Qz5 Qz670 Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Import Qz1f4a.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example counter92:counter_route(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma dispatch_key_gap input ctxt s0 k s bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(tail_transaction_floor input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j & Fit & _ & Name).
destruct(proj1 journal_globals_fixed)as(Stable & All).
rewrite(proj2(reached_keeps_key _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as <-;exact Fit.
Qed.

Theorem tload_storage_step input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).

pose proof Head as(_ & _ & _ & z & l0 & pri & _ & (r0 & ll & _ & _ & (h0 & o & rr & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Name & _) & _) & _) & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs) D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia) ltac:(lia) Call)as(_ & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold tload_keep;lia|lia]. }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
refine(storage_rows_step s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(cache_slot_below_block s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(heap_fold s hp h H H0)as Eq;subst h.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k s ws kb D Site (proj1 R) Kb))as Bottom.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply Mem.
-- unfold contained_word,tload_keep in *;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(cache_regions_fit s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold tload_keep;lia|lia].
- intros h os fs hot Layout;pose proof(heap_fold s hp h H(proj1 Layout))as Eq;subst h.
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp os fs hot Layout Pt A (conj(N.le_refl _)Max) _ _ Dom Byte _).
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros q Cell;apply W.
* exact(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* intros K1 K2.
destruct Cell as[I|[I|[I|(r & c & len & I & Seg & Fq)]]];unfold contained_word in *;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Region:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first (block_key_address bs) 64)
by(left;apply Qzdef.active_key_region).
specialize(Away _ _ c len Region Seg);unfold segment_apart in Away;lia.
- intros addr lo inner Rows.
refine(beacon_interval_rows s t bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(heap_fold s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End Qz30bd.

Module Qz30be.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzc09 Qz6aa Qzd4 Qz4a Qz2b35 Qzc0c Qz54 Qzed2 Qz1342 Qze97 Qz5 Qz2ab1 Qz670 Qzc08 Qz11bd Qz271e Qz6a5 Qz8c5 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* An observer may name any of the six block tables by its saved header.
   The read mark at offset 72 has a separate growth rule. *)
Definition block_scan_snapshot {F}(s t:state 64 F)bs :=
forall spec,List.In spec block_rows ->forall z h br,instance_ready z h br ->
gas_cell s bs(record_offset spec)=panSem.Word(table_address br) ->
owns_kept(instance_segments br)z s ->
gas_cell t bs(record_offset spec)=panSem.Word(table_address br) /\
owns_kept(instance_segments br)z t.

Lemma block_snapshot_start {F}(s:state 64 F)bs:block_scan_snapshot s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.

Lemma block_snapshot_frame {F}(s u v:state 64 F)bs:
state_frame v=state_frame u ->block_scan_snapshot s u bs ->block_scan_snapshot s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(gas_cell(state_frame v)bs(record_offset spec)=panSem.Word(table_address br) /\
owns_kept(instance_segments br)z(state_frame v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.

Lemma block_snapshot_trans {F}(s u v:state 64 F)bs:
block_scan_snapshot s u bs ->block_scan_snapshot u v bs ->block_scan_snapshot s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm & K).
exact(B spec I z h br R Nm K).
Qed.

Lemma block_snapshot_kept {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
List.NoDup(map table_address((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->owns_kept(scan_kept s bs tx(os++fs))s t ->
block_scan_snapshot s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(kept_gas_cell s t _ bs 80 (record_offset spec) Keep (or_introl(conj eq_refl eq_refl))
ltac:(pose proof(block_row_offsets spec J);lia) Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & T & ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(source_forall2_left _ _ _ B spec J)as(q & I & (_ & Stamp) & _).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:instance_segments br(table_address br)88)by(left;auto).
pose proof(proj2(instance_span z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->gas_cell s(table_address br)i=gas_cell z(table_address br)i).
{ intros i Low;unfold gas_cell;apply(Old _ _ _ Head).
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Same:br=q).
{ pose proof(read_reusable_instance s hp q(Rd q Incl))as Read.
rewrite <-Addr in Read;unfold read_table_instance,read_table_word in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(read_reusable_instance z h br(fresh_instance_is_reusable z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans (Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+ destruct Bound as((_ & M) & _);change(gas_cell s bs 72=panSem.Word(table_address mark))in M.
change(table_address q<>theWord(gas_cell s bs 72));rewrite M.
rewrite <-!List.app_assoc in ND;apply(distinct_parts prefix _ q mark ND I);now left.
+ destruct(source_forall2_left _ _ _ Tl (Build_record_table 40 52 56 8) ltac:(cbn;tauto))
as(codeRow & Ic & (_ & Code) & _).
change(gas_cell s tx 40=panSem.Word(table_address codeRow))in Code.
change(table_address q<>theWord(gas_cell s tx 40));rewrite Code.
rewrite <-List.app_assoc in ND.
apply(distinct_parts (prefix++[mark]) _ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End Qz30be.

Module Qz30bf.
Import Qze98.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qzd65 Qz2716 Qz6aa Qz1052 Qz1051 Qz8b7 Qzd4 Qz3 Qz1 Qz270a Qzd62 Qz44f Qz4a Qz170b Qz170d Qz271d Qz271f Qz2704 Qz1321 Qz107b Qz1076 Qz2b35 Qz5d5 Qzd5d Qz81 Qz54 Qzed2 Qz1801 Qz16af Qz1783 Qze3 Qz171c Qz17e4 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz17e7 Qz11bd Qz159 Qzc06 Qzd60 Qz10e4.
Open Scope N_scope.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque evaluate guest_table guestAst.

(* Only segments below the transaction record need an entry witness.
   Newly allocated arrays cannot overlap any of those segments. *)
Definition mark_covered {F}(s:state 64 F)bs (tx:word 64)(X:word 64->N->Prop) :=
forall h r,reusable_instance_ready s h r ->gas_cell s bs 72=panSem.Word(table_address r) ->
forall b len,instance_segments r b len ->w2n b<w2n tx ->X b len.

Definition mark_step {F}(s t:state 64 F)bs tx :=
forall X,mark_covered s bs tx X ->mark_covered t bs tx X.

Lemma mark_step_frame {F}(s t:state 64 F)bs tx:
state_frame t=state_frame s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r (Base & Width & Wide & Live) Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal (@memory 64 _) E).
refine(Prev hp r (conj Base(conj Width(conj Wide _))) _ b len Seg Early).
- refine(reusable_contents_frame t s hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl
(eq_sym(f_equal (@memaddrs 64 _) E)) (eq_sym(f_equal (@be 64 _) E)) _).
intros;now rewrite Mem.
- unfold gas_cell in *;now rewrite Mem in Slot.
Qed.

Lemma reusable_index_segment {F}(s:state 64 F)(hp:word 64)top r q b k:
reusable_instance_ready s top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
instance_segments q b k ->instance_segments r b k \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live) Addr [->|Low] Seg;[left;exact Seg|].
destruct Live as(Min & Ak & An & Ao & End & Shape).
destruct Shape as(pos & next & live & slots & ((F0 & N0 & O0) & K0 & K1 & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.

Lemma mark_step_growth {F}(s t:state 64 F)bs tx h top r q:
reusable_instance_ready s h r ->gas_cell s bs 72=panSem.Word(table_address r) ->
reusable_instance_ready t top q ->gas_cell t bs 72=panSem.Word(table_address q) ->
w2n tx<=w2n h ->table_address q=table_address r ->
(q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(reusable_address_unique t top hp q u Q Ru Same).
subst u;destruct(reusable_index_segment t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.

Theorem storage_mark_step input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret (wanted:word 64->Prop) X(scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
index_message_separation en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall h,heap_ptr_at en h ->w2n bo+72<=w2n h) ->
(forall addr,has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr) ->
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64).
{ intros b0 size [(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell en bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J) buf 64 b0 size Scratch Seg)as Apart0;unfold segment_apart in *;lia. }
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg (outer & SlotField & Indexed) Get Time.
exact(proj1(proj1(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg SlotField Indexed Owned (fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en (index_record_alloc true)pre ->Tables pre ->heap_ptr_at pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->segment_apart b n buf 64) /\storage_index_live pre h buf Z /\runtime_tables_owning pre bs tx msg fence first owns /\covers_runtime_lookup pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z & B & Diff0 & NewLive & C & Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb) C)))). }
destruct(scan_row_separation input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret
D Sys At U Pair Ret RowLow Room ltac:(lia) H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia) SepBuf CacheSites
ltac:(lia) ltac:(lia) ltac:(lia) Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Final & _).
exact(mark_step_growth en t bs tx hp h r q (fresh_instance_is_reusable en hp r Ready) (proj2 Bind)
(proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final))) ltac:(lia) Eq Loc).
Qed.

Lemma mark_step_trans {F}(s u t:state 64 F)bs tx:
mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.

Lemma mark_step_writer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->owns_kept X s t ->mark_step s t bs tx.
Proof.
intros((h & os & fs & ws & H & _ & _ & BT & TF & _ & _ & _ & _ & _ & B & T & W & Group & _) &
hp & parts & records & zones & old & fresh & index & _ & _ & Bl & _ & _ & Ready & _) Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(r & I & (_ & Field) & _).
change(gas_cell s bs 72=panSem.Word(table_address r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(source_forall2_left _ _ _ B account_index_table ltac:(apply in_or_app;right;now left))
as(other & J & (_ & Nm) & _).
change(gas_cell s bs 72=panSem.Word(table_address other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:gas_cell t bs 72=panSem.Word(table_address r)).
{ rewrite <-Field;unfold gas_cell.
assert(InBs:contained_word bs 80 (bs+n2w 72)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover (bs+n2w 72)%w (or_introl InBs))
as(b & k & A & C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(unchanged_row_header_identity s t hp top r q (fresh_instance_is_reusable s hp r R)
Q (eq_sym Addr) _).
intros a C.
assert(Cell:lookup_layout_cell bs tx msg ((os++fs)++ws) a).
{ right;right;right;exists other,(table_address r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj (or_introl(conj Eq eq_refl)) C). }
destruct(Cover a Cell)as(p & l & A & D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r (fresh_instance_is_reusable s hp r R) Field b len Seg Early).
Qed.
End Qz30bf.

Module Qz30c0.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qz6aa Qzd4 Qz2b35 Qzc0c Qz30be Qz2c35 Qz17e4 Qz5 Qz2ab1 Qzc08 Qz271e Qz6a5 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma storage_scan_snapshot {F}(mid s:state 64 F)bs tx sources:
w2n bs+72<dimword 64 ->history_stable_rows mid s bs tx sources ->
block_scan_snapshot mid s bs.
Proof.
intros Fit (h & os & fs & Bl & _ & Ready & _ & Keep) spec J z h0 br R Name Old.
pose proof(eq_trans(kept_gas_cell mid s _ bs 72 (record_offset spec) Keep
(or_introl(conj eq_refl eq_refl))(block_row_offsets spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(source_forall2_left _ _ _ Bl spec J)as(cur & InB & (_ & B) & _).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur (or_introl InB))as I.
assert(Same:cur=br).
{ refine(unchanged_row_header_identity z s h0 h br cur (fresh_instance_is_reusable z h0 br R)
(Ready cur I)(eq_sym Addr) _).
intros a C;refine(eq_trans(Keep (table_address br) 88 a _ C)
(Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End Qz30c0.

Module Qz30c1.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzc09 Qz6aa Qzd4 Qz4a Qz2b35 Qzc0c Qz54 Qzed2 Qz1342 Qze97 Qz5 Qz2ab1 Qz670 Qzc08 Qz11bd Qz271e Qz6a5 Qz8c5 Qz10e4.
Import Qz30bf Qz30c0 Qz2aeb Qz6f5 Qz17e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Vector writes and code marking never touch the block read header. *)
Lemma mark_step_header {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
List.NoDup(map table_address((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->owns_kept(scan_kept s bs tx(os++fs))s t ->
(forall r,List.In r os ->table_address r=load_table(memory s)bs 72 ->instance_ready s hp r) ->
(forall r,List.In r os ->table_address r<>load_table(memory s)tx 40 ->
forall a,contained_word(table_address r)88 a ->memory t a=memory s a) ->
mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Stamp) & _).
change(gas_cell s bs 72=panSem.Word(table_address q))in Stamp.
rewrite(kept_gas_cell s t _ bs 80 72 Keep (or_introl(conj eq_refl eq_refl)) ltac:(lia) Fit),Stamp in Field.
injection Field as Addr.
assert(Q:instance_ready s hp q).
{ apply(Fresh q I);change(table_address q=theWord(gas_cell s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(unchanged_row_header_identity s t hp h q row(fresh_instance_is_reusable s hp q Q)
R (eq_sym Addr) (Header q I _)).
destruct(source_forall2_left _ _ _ Tl (Build_record_table 40 52 56 8) ltac:(cbn;tauto))
as(codeRow & Ic & (_ & Code) & _).
change(gas_cell s tx 40=panSem.Word(table_address codeRow))in Code.
change(table_address q<>theWord(gas_cell s tx 40));rewrite Code.
rewrite <-List.app_assoc in ND.
apply(distinct_parts os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q (fresh_instance_is_reusable s hp q Q) Stamp b len Seg Early).
Qed.
End Qz30c1.

Module Qz30c2.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz159 Qz17fb Qzc08 Qz107e Qz10e4 Qzed2 Qz4f.

Import Qz17fc Qz670 Qz1803.
Open Scope N_scope.

(* The account scan never changes the storage index. Its arrays may
   have moved during a previous storage scan. Keep the upper bound
   independent of the key buffer and reserve the caller's live rows. *)
Definition storage_window (dir buf limit:word 64)(keep:word 64->N->Prop) b len :=
w2n dir<=w2n b /\ w2n b+len<=w2n limit /\ segment_apart b len buf 64 /\
forall p k,keep p k ->segment_apart b len p k.

Definition named_storage_window {F}(s:state 64 F) dir buf limit keep :=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->storage_window dir buf limit keep b len.

Lemma storage_window_origin {F}(s t:state 64 F) dir buf limit keep:
storage_index_origin s t ->named_storage_window s dir buf limit keep ->
named_storage_window t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0 & P & G & I);exact(W h0 r P G I).
Qed.

Lemma storage_window_span {F}(s:state 64 F)dir buf limit keep:
named_storage_window s dir buf limit keep ->named_storage_index_span s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L & U & _);auto.
Qed.




Lemma storage_window_from_instance {F}(s:state 64 F) dir buf limit keep hp ix:
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->(forall b len,instance_segments ix b len ->storage_window dir buf limit keep b len) ->
named_storage_window s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(reusable_address_unique s hp h ix q (fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End Qz30c2.

Module Qz30c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzdef Qz11b8 Qz107e Qz8b7 Qz114b Qzd4 Qz3 Qz17c Qz17cc Qz1edc Qz17d2 Qzd62 Qz4a Qz18 Qzdf7 Qz30c2 Qz6f5 Qz1805 Qz1801 Qz1783 Qze97 Qz670 Qzc08 Qz8f2 Qz1803 Qz11be Qz17cf Qz17cd Qz17ce Qz17d0 Qz6a5 Qz159 Qzc06 Qzd60 Qz8c5.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem window_code_lookup (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X Y:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
named_storage_window s dir buf tx reserve ->
w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership Y t dir packet) /\ storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(code_lookup_storage_extension s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & FM & MF & FP & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qzdef.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key q rv M H A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Top as(top & Pt & Al & Grow).
assert(Addr:load_table(memory s)tx 40=table_address q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(table_address q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(body,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Live:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0 & Wi & Wide & Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Old (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(table_contents_segments _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo & Size & End).
destruct(Window b len Seg)as(Left & Right & _);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(reusable_segment_above_address s hp q c k Row Src);left;lia. }
destruct Accounts as(_ & Base & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
split;cycle 1.
{ split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(storage_window_from_instance t dir buf tx reserve top item NamedT Live (Span hp item H Named Ready60))|].
unfold load_table;rewrite(Keep tx 72 (tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq & _)& _);destruct Dir as(_ & _ & LD & _);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k (or_intror(conj eq_refl eq_refl)) S).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Live Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Pt (proj1 Grow)(or_introl eq_refl) KeptName _).
intros p len Piece a Cell;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cover hp q H Row (proj2 Slot) c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qz30c3.

Module Qz30c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd62 Qzd5e Qz378 Qz2b35 Qz30bf Qz16af Qz177c Qz1101 Qz1789 Qze99 Qzd64 Qz17de Qzd65 Qzd4 Qzed2 Qz8c5 Qzc0c Qz4a Qz6a5 Qz1 Qzc06 Qz8b7 Qze97 Qz1052 Qz17e0 Qz1049 Qz18 Qz1e Qz5 Qzd5d Qzd60 Qz10e4 Qz6aa Qzc08 Qz670 Qz81 Qzf0d Qz15b8 Qz159 Qzc09 Qz3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma mark_step_back {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->
exists hp,heap_ptr_at s hp /\instance_ready s hp r /\gas_cell s bs 72=Word(table_address r)) ->
mark_step s t bs tx.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & index & H & _ & Bl & _ & _ & Ready & _) Back X Prev h r R Name b len Seg Early.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Stamp) & _).
change(gas_cell t bs 72=Word(table_address q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0 & _ & R0 & Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(reusable_address_unique t h hp r q R
(fresh_instance_is_reusable t hp q Q)Addr).
subst r;exact(Prev h0 q (fresh_instance_is_reusable s h0 q R0) Slot b len Seg Early).
Qed.

Theorem account_key_mark_step {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Rest).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,instance_ready s hp r ->(forall b len,instance_segments r b len ->segment_apart buf 64 b len) ->read_table_instance t(table_address r)=read_table_instance s(table_address r)).
{ intros rr Rdy A;assert(S:instance_segments rr(table_address rr)88)by(left;auto).
pose proof(instance_span s hp rr _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address rr)off=gas_cell s(table_address rr)off).
{ intros off O;unfold gas_cell;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold segment_apart in A;lia. }
unfold read_table_instance,read_table_word;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Kept:gas_cell t bs 72=gas_cell s bs 72)by(unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ (or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,instance_segments q b len ->segment_apart buf 64 b len)
by(intros b len S0;exact(proj2(proj1 G q InQ) buf 64 b len Own S0)).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r Rt),<-Id,(Same q Live Away);exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Live))).
subst r;exact(Cov hp q (fresh_instance_is_reusable s hp q Live) S).
Qed.
End Qz30c4.

Module Qz30c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e42 Qz17e1 Qz17ea Qz17f2 Qzd65 Qz11b8 Qz8d7 Qz1101 Qz107e Qz1052 Qz1049 Qzd5a Qz1806 Qz8b7 Qz117f Qz1180 Qz114b Qz3 Qz17c Qz17d3 Qz1 Qzd62 Qz44f Qz4a Qz23 Qz10e8 Qz17de Qz170b Qz18 Qz8e9 Qz2ac Qz5d5 ProtectedGlobal Qz81 Qzed2 Qz30c2 Qz6f5 Qz1805 Qz17db Qz1801 Qz1783 Qzc54 Qz670 Qzc08 Qz1e Qz1803 Qz11be Qz17cf Qz17dd Qz17cd Qz17ce Qz180d Qz159 Qzc06 Qz10e4 Qz1155 Qzcee Qzd14.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.

Local Abbreviation allocation:=(index_record_alloc false).
Theorem window_account_index_key_indexed_scan (reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->account_index_tables_covered s bs X ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
named_storage_window s dir buf tx reserve ->evaluate(p,s)=(None,t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X t dir packet) /\storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_key_storage s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
assert(Ret:instance_ready t hp item).
{ destruct Ready60 as(Base & WidthI & Wide & Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item)_ Live (N.le_refl _) WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named (conj Base(conj WidthI(conj Wide Live))) b len Seg);unfold storage_window,segment_apart in *;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp hp item H Named Ready60 ltac:(now rewrite Gl) Ret)|split]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60 (conj Ret Guard));[|now rewrite Gl].
refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g (strlit "bal_accounts"))Gl) _).
intros b len Part a C;apply Words.
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb (proj1(proj2(proj2(proj2 Regions)))) b len (or_intror Part))as Away.
unfold contained_word,segment_apart in *;lia.
- apply(storage_window_from_instance t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold load_table;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & Tx & _).
rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem window_account_allocation_indexed_scan (reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
index_message_separation s msg ->named_storage_window s dir buf tx reserve ->named_builder_indices_apart s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\named_builder_indices_apart t /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_allocation_storage initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len \/ instance_segments item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [[Phys|[Seg|TxSeg]]|BufReg] Piece;[|exact(builder_indices_apart_sym _ _ (Pairs hp ix item H Name Named Ready Ready60) b n0 c k Seg Piece)|exact(IXapart _ _ _ _ (or_intror(or_introl TxSeg)) Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg)) C);specialize(Slab b len Seg);unfold storage_window,segment_apart in *;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Ret)|split;[exact(storage_window_from_instance t dir buf tx reserve top item NamedT Ret (Span hp item H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir Ms Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a (or_introl Phys) C).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold contained_word,segment_apart in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(reusable_address_unique t h top st item(fresh_instance_is_reusable t h st Rs)(fresh_instance_is_reusable t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=replace_arrays ix arrays).
{ apply(reusable_address_unique t h top ac _ (fresh_instance_is_reusable t h ac Ra)(fresh_instance_is_reusable t top _ New)).
assert(NamedA:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)))by(rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(builder_indices_apart_relocate s t hp top ix item _ Ready60 New eq_refl Origin (Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _ (or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem window_account_witness_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
named_storage_window en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X last dir packet) /\ storage_index_origin en last /\ named_storage_window last dir buf tx reserve /\load_table(memory last)tx 40=load_table(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(account_witness_registered_storage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv (proj1 Me) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold heap_ptr_at in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key) _ _ Run)as Gl.
assert(Lower:catalog_address_floor dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(witness_word_kept en last a rv (proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in *;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base & W & Wide & Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame en last hp next _ _ _ (table_lanes item)_ Live (proj1 Grow) W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir & _);pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD & _);apply Keep;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(register_independent_storage_index last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame en last hp next dir parts parts records zones Dir Me Dom Byte Hn (proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:storage_index_private_reads en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_ & _ & End).
apply Keep;unfold contained_word in C;lia.
- exact(storage_window_from_instance last dir buf tx reserve next item NamedT Ret (Span hp item H Named Ready60)).
- unfold load_table;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h & os0 & fs0 & ws0 & Ptr & A & Lim & BT & TF & FM & MF & FP & _);
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz30c5.

Module Qz30c6.
Import Qz30bf Qz30c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import alignment.
Import panLang.
Import Qz1e41 Qz1e43 Qz1e42 Qz17e1 Qz17f9 Qz26fe Qz2ae2 Qz17f5 Qz17e5 Qz1808 Qz17f7 Qz17f6 Qzd65 Qz11b8 Qz1807 Qz17f3 Qz17f4 Qz8d7 Qz1c3 Qz6aa Qz1101 Qz107e Qz1052 Qz1049 Qz2ae1 Qz1806 Qz1051 Qz8b7 Qz1094 Qz114b Qzd4 Qz3 Qz17c Qz17d3 Qz1 Qz8d5 Qz450 Qzd62 Qz44f Qz4a Qz23 Qz170b Qz17e0 Qz1782 Qz1458 Qz1802 Qz1e3f Qz17fa Qz18 Qz107b Qz8e9 Qz17ec Qz2ac Qz5d5 Qz180f Qzcdb Qze1 Qz81 Qz8b8 Qz54 Qzed2 Qz30c2 Qz30c5 Qz6f5 Qz1805 Qz178c Qz177c Qz1801 Qz16af Qz1783 Qzefe Qze3 Qz171c Qze97 Qz5 Qz180e Qz670 Qzc08 Qz1e Qz1803 Qz11be Qz17cf Qz17cd Qz17ce Qz6a5 Qz159 Qzc06 Qzd60 Qz8c5 Qz10e4.
Open Scope N_scope.
(* Reserve the same regions from the block read through the optional
   witness lookup and allocation, including the account-index hit. *)
Lemma scan_window_frame {F}(s t:state 64 F)dir buf tx reserve:
state_frame t=state_frame s ->named_storage_window s dir buf tx reserve ->named_storage_window t dir buf tx reserve.
Proof. intros E;exact(storage_window_origin s t dir buf tx reserve(storage_index_origin_frame s t E)). Qed.

Theorem window_registered_block_insert_indexed_scan (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->table_address r=dst ->forall c k,instance_segments r c k ->X c k) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
named_storage_window s dir buf tx reserve ->named_storage_index_apart s dst ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
(br=account_index_table ->mark_step s t bs tx) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\named_storage_index_apart t dst /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(registered_block_insert_storage s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(registered_indexed_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(bound_block_insert_origin s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item0 & Named & Width60 & Ready60 & Guard) & IX).
assert(E:hp=h)by(unfold heap_ptr_at in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(row_binding_member s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(reusable_address_unique s hp hp r item(fresh_instance_is_reusable s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(gas_cell s bs(record_offset br)=Word(table_address item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item0))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item0).
{ destruct Ready60 as(Base & Wi & Wide & Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item0)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(L & Size0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(apart_as_segments(instance_segments item0)r)(builder_indices_apart_sym r item0 Separated) b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0 & os0 & fs0 & ws0 & Ptr & _ & _ & Low & High & FM & MF & FH & _).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(mark_step_growth s t bs tx hp top r q (fresh_instance_is_reusable s hp r Ready) _ (fresh_instance_is_reusable t top q New) _ ltac:(lia) (eq_trans IdT(eq_sym Id)) Origin).
- rewrite Id;exact D.
- rewrite IdT;change(gas_cell s bs 72=Word dst)in D;rewrite <-D;unfold gas_cell.
apply(W bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(storage_window_from_instance t dir buf tx reserve top item0 NamedT Ret (Span hp item0 H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L & Size0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(apart_as_segments(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size (-> & ->) Seg;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir (Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg) b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(reusable_address_unique t h top ix' item0(fresh_instance_is_reusable t h ix' ReadyI)(fresh_instance_is_reusable t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(reusable_address_unique t h top r' q(fresh_instance_is_reusable t h r' ReadyR)(fresh_instance_is_reusable t top q New));congruence).
subst ix' r';exact(builder_indices_apart_relocate s t hp top r item0 q Ready60 New (eq_trans IdT(eq_sym Id)) Origin Separated).
- unfold load_table;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & TF & _);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem window_account_read_mark_indexed_scan (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_window s dir buf tx reserve ->named_storage_index_apart s (load_table(memory s)bs 72) ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
mark_step s t bs tx /\
storage_index_origin s t /\named_storage_window t dir buf tx reserve /\named_storage_index_apart t (load_table(memory t)bs 72) /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y,(forall b len,X b len ->Y b len) /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h & os & fs & ws & _ & _ & _ & BL & TL & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) rv (proj1 M) Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->table_address r=table_address q ->forall b len,instance_segments r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in P;now rewrite Entry in P|change(instance_ready(state_frame en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:load_table(memory s)bs 72=table_address q)by(change(theWord(gas_cell s bs(record_offset account_index_table))=table_address q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(window_registered_block_insert_indexed_scan reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X Me Ie Cov Member InSpec eq_refl D S I T K V (scan_window_frame s en dir buf tx reserve Entry Span)(named_storage_apart_frame s en _ Entry Away) Body)
as(MarkStep & FinalIx & Origin & SpanF & ApartF & ReadF).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(registered_block_insert_storage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final & W & top & row & Hp & R & Id & All).

set(Y:=read_mark_regions en fin X)in *.
assert(Cell:gas_cell fin bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply(W bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:load_table(memory t)bs 72=table_address q).
{ change(load_table(memory(state_frame t))bs 72=table_address q);rewrite Exit;unfold load_table;change(theWord(gas_cell fin bs 72)=table_address q);rewrite Cell;change(theWord(gas_cell en bs(record_offset account_index_table))=table_address q);rewrite D;reflexivity. }
split;[exact(mark_step_trans s en t bs tx(mark_step_frame s en bs tx Entry)(mark_step_trans en fin t bs tx(MarkStep eq_refl)(mark_step_frame fin t bs tx Exit)))|].
split;[exact(storage_index_origin_trans s en t (storage_index_origin_frame s en Entry)(storage_index_origin_trans en fin t Origin (storage_index_origin_frame fin t Exit)))|].
split;[exact(scan_window_frame fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(named_storage_apart_frame fin t _ Exit ApartF)|split]].
- change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(indexed_storage_ownership_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:instance_ready fin hp r)by(change(instance_ready(state_frame t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:gas_cell fin bs 72=Word(table_address r))by(change(gas_cell(state_frame t)bs 72=Word(table_address r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(reusable_address_unique fin hp top r row(fresh_instance_is_reusable fin hp r Rf)(fresh_instance_is_reusable fin top row R));change(gas_cell en bs 72=Word(table_address q))in D;congruence).
subst r;exact All.
Qed.
Theorem window_initialized_prior_account_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_window s dir buf tx reserve ->scan_index_separation s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step s t bs tx /\
storage_index_origin s t /\named_storage_window t dir buf tx reserve /\ scan_index_separation t bs /\ load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\builder_index_origin s t /\block_index_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(mark_step_frame s t bs tx Eq)|]. split;[exact(storage_index_origin_frame s t Eq)|]. split;[exact(scan_window_frame s t dir buf tx reserve Eq Span)|split;[exact(scan_index_separation_frame s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>load_table(memory z)tx 40) Eq)|]]].
exists X;split;[auto|];split;[exact(lookup_coverage_same_frame s t bs tx msg owns X Eq)|];split;[exact(builder_index_origin_frame s t Eq)|split;[exact(block_index_covered_frame s t bs X Eq Cover)|]];exact(indexed_storage_ownership_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in Hp;now rewrite Entry in Hp|change(instance_ready(state_frame en)hp r)in R;now rewrite Entry in R|change(gas_cell(state_frame en)bs 72=Word(table_address r))in S;now rewrite Entry in S]. }
destruct(window_account_read_mark_indexed_scan reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE (scan_window_frame s en dir buf tx reserve Entry Span)(proj2(scan_index_separation_frame s en bs Entry InitialSep)) Exec)as(MarkStep & OriginM & SpanM & ApartM & WM & Y & Ext & Reg & Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec)as Am.
pose proof(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(window_account_witness_indexed_scan reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (Ext _ _ Xprefix) Wide (indexed_storage_ownership_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(scan_window_frame fin before dir buf tx reserve Next SpanM) RunW ltac:(lia))as(Done & OriginW & SpanW & WW).
assert(SepF:scan_index_separation fin bs)by(exact(conj(builder_pair_from_origins en fin Am OriginM (proj1(scan_index_separation_frame s en bs Entry InitialSep))) ApartM)).
assert(SepW:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage before last bs OriginW);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Done))|exact(scan_index_separation_frame fin before bs Next SepF)].
intros h r P0 R0 [B0|N0] W Older.
- destruct(Bw h r P0 R0 B0)as(h0 & Ptr & R & B1);exact(Older h0 r Ptr R (or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0 & Ptr & R & N1);exact(Older h0 r Ptr R (or_intror N1)). }
split.
{ exact(mark_step_trans s en t bs tx(mark_step_frame s en bs tx Entry)
(mark_step_trans en fin t bs tx MarkStep
(mark_step_trans fin before t bs tx(mark_step_frame fin before bs tx Next)
(mark_step_trans before last t bs tx
(mark_step_back before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done) Bw)
(mark_step_frame last t bs tx Exit))))). }
split;[exact(storage_index_origin_trans s en _ (storage_index_origin_frame s en Entry) (storage_index_origin_trans en fin _ OriginM (storage_index_origin_trans fin before _ (storage_index_origin_frame fin before Next) (storage_index_origin_trans before last _ OriginW (storage_index_origin_frame last t Exit)))))|].
split;[exact(scan_window_frame last t dir buf tx reserve Exit SpanW)|split;[exact(scan_index_separation_frame last t bs Exit SepW)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;change(load_table(memory last)tx 40=load_table(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(account_mark_lookup_coverage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me (proj1 Te)(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(lookup_coverage_same_frame s en bs tx msg owns X Entry Cs) Ext Block Exec)as Cf.
apply(lookup_coverage_same_frame last t bs tx msg owns Y Exit).
exact(account_witness_keeps_lookup_coverage input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia) Y (lookup_coverage_same_frame fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(builder_index_origin_trans s en t (builder_index_origin_frame s en Entry)(builder_index_origin_trans en fin t _ (builder_index_origin_trans fin before t (builder_index_origin_frame fin before Next)(builder_index_origin_trans before last t _ (builder_index_origin_frame last t Exit))))).
- exact(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec).
- exact(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia)). }
split.
{ apply(block_index_covered_frame last t bs Y Exit);intros hp r H R S.
destruct(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia) hp r H R S)as(h0 & P0 & R0 & S0).
exact(block_index_covered_frame fin before bs Y Next Block h0 r P0 R0 S0). }
exact(indexed_storage_ownership_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.

Theorem window_initialized_account_miss_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_window s dir buf tx reserve ->scan_index_separation s bs ->evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx /\
storage_index_origin s t /\named_storage_window t dir buf tx reserve /\scan_index_separation t bs /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(window_initialized_prior_account_indexed_scan reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (scan_window_frame s g dir buf tx reserve En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(MarkStep & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,heap_ptr_at a h ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready a h r ->forall b len,instance_segments r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(builder_index_origin_trans s g a (builder_index_origin_frame s g En)(builder_index_origin_trans g m a Origin(builder_index_origin_frame m a After)) h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P (registered_scan_with_tables g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(indexed_storage_ownership_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(scan_index_separation_frame m a bs After SepM)as SepA.
destruct(window_account_allocation_indexed_scan reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA RegA (index_separation_same_frame m a msg After Sep)(scan_window_frame m a dir buf tx reserve After SpanM)(proj1 SepA) Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(account_index_allocation_storage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA (forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (index_separation_same_frame m a msg After Sep) Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:scan_index_separation z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(block_pointer_from_runtime z bs tx msg fence first owns (proj1 DoneI))as(tab & Cell).
change(table_address r=theWord(gas_cell z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold heap_ptr_at in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(table_address r=theWord(gas_cell a bs 72));now rewrite B0. }
split.
{ exact(mark_step_trans s g t bs tx(mark_step_frame s g bs tx En)
(mark_step_trans g m t bs tx MarkStep
(mark_step_trans m a t bs tx(mark_step_frame m a bs tx After)
(mark_step_trans a z t bs tx
(mark_step_back a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI)
(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc))
(mark_step_frame z t bs tx Exit))))). }
split;[exact(storage_index_origin_trans s g _ (storage_index_origin_frame s g En) (storage_index_origin_trans g m _ OriginM (storage_index_origin_trans m a _ (storage_index_origin_frame m a After) (storage_index_origin_trans a z _ OriginS (storage_index_origin_frame z t Exit)))))|].
split;[exact(scan_window_frame z t dir buf tx reserve Exit SpanZ)|split;[exact(scan_index_separation_frame z t bs Exit SepZ)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) After). }
exists(read_mark_regions a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(lookup_coverage_same_frame m a bs tx msg owns Y After (Track(lookup_coverage_same_frame s g bs tx msg owns X En Cs)))as Ca.
pose proof(account_allocation_lookup_coverage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (index_separation_same_frame m a msg After Sep) Alloc Y Ca)as Cz.
apply(lookup_coverage_same_frame z t bs tx msg owns _ Exit).
exact(lookup_coverage_ext z bs tx msg owns Y(read_mark_regions a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(indexed_storage_ownership_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(account_index_covered_frame z t bs _ Exit);intros hp r H R [Field|Name] b0 len Piece.
- destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(block_index_covered_frame m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(reusable_address_unique z hp top r ix(fresh_instance_is_reusable z hp r R)(fresh_instance_is_reusable z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem window_initialized_account_index_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x (function_body guestFn_idx_start_account) en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->evaluate((function_body guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step en t bs tx /\
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx /\Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
set(Post:=fun a=>mark_step en a bs tx /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns Y) /\account_index_tables_covered a bs Y /\Reg a Y).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (Hist & T & Cx & Mk & A);split;[exact(mark_step_trans en a b bs tx Hist(mark_step_frame a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(After:forall a b,state_frame b=state_frame a ->Post a ->Post b).
{ intros a b E (Hist & Y & Ext & Cx & C & T);split;[exact(mark_step_trans en a b bs tx Hist(mark_step_frame a b bs tx E))|]. exists Y;exact(conj Ext(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns Y E(Cx Ce))(conj(account_index_covered_frame a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(After(state_frame t)t(eq_sym(Id t))).
refine(builder_index_miss_post false en buf Pre Post _ Me _ _ t ret KB (Fr en _ (Id en)(conj (mark_step_frame en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))) Run).
- intros a (Hist & T & Trk & I0 & _);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Fr b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as(Hist & (Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(window_account_index_key_indexed_scan reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
split;[exact(mark_step_trans en a b bs tx Hist(account_key_mark_step a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached (function_body guestFn_idx_start_account) en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as(Hist & (Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(window_initialized_account_miss_indexed_scan reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide (fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N)) Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep & Origin & SpanB & SepB & WB & Y & Ext & Step & Covered & Done).
split;[exact(mark_step_trans en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered (conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))))).
Qed.
End Qz30c6.

Module Qz30c7.
Import Qz2ad1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qz2ad8 Qz17e1 Qz177e Qz15b7 Qz2ae6 Qz17e3 Qz17e6 Qzd65 Qz105f Qz1c3 Qz107e Qz1051 Qz8b7 Qz6fe Qz1094 Qz11e5 Qzd4 Qz3 Qz17c Qz2ad5 Qz17d3 Qz2ad7 Qz1 Qzd62 Qz44f Qz4a Qz23 Qz170b Qz178e Qz1782 Qz1812 Qz1810 Qz1802 Qz116c Qz2ad3 Qz2ae0 Qz2ad4 Qz2ad2 Qz1454 Qz18 Qzdf7 Qz8e9 Qz2ac Qz5d5 Qz673 Qz180f Qz17d7 Qze1 Qz81 Qz8b8 Qz2ad9 Qz54 Qz30c2 Qz30c3 Qz30c6 Qz6f5 Qz1455 Qz177c Qz1801 Qz16af Qz1783 Qze3 Qze97 Qzf0d Qz5 Qz180e Qz1781 Qz15b8 Qz177d Qz670 Qzc08 Qz1010 Qz1e Qz8f2 Qz17e7 Qz1803 Qz6a5 Qz140e Qz628 Qz5ff Qz159 Qz15ba Qz1189 Qz17ff Qz10bd.
Import Qz629 Qzd1.
Open Scope N_scope.
(* Keep the storage arrays below the transaction, and the transaction
   read row above it, so code lookup cannot alias a moved array. *)
Definition window_scan_state (reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) /\
named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\w2n tx<=w2n(load_table(memory u)tx 40) /\named_storage_index_covered u X.
Lemma window_scan_frame (reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame v=state_frame u -> window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
window_scan_state reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E (Reg & Span & S & Ptr & Cov);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(scan_window_frame u v dir buf tx reserve E Span)|split;[exact(scan_index_separation_frame u v bs E S)|]]].
split;[change(w2n tx<=w2n(load_table(memory(state_frame v))tx 40));now rewrite E|exact(named_storage_coverage_origin u v X X (storage_index_origin_frame u v E)(fun _ _ H=>H) Cov)].
Qed.
Theorem window_vector (reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
named_storage_window u dir buf tx reserve ->storage_index_origin u z /\ named_storage_window z dir buf tx reserve /\load_table(memory z)tx 40=load_table(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime & Cat).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd vector_bodies)by(change(List.In cmd(map snd account_vector_targets));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key (builder_index_name flag)vector_index_family cmd=true).
{ intros [];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & Storage & ix & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & Max & BT & TF & FM & MF & FP & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_preserves_catalog_instance start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand (conj Ready60 Guard))
as(top & more & rs & zs & Grow & Step & End & Live & GuardT).
split;[exact(storage_index_origin_from_row u z hp top ix H Named Ready60 ltac:(rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named) Live)|].
split.
- apply(storage_window_from_instance z dir buf tx reserve top ix);[rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand)as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
unfold load_table;rewrite(Keep tx 72 _ (proj1(proj2 Regions)));[reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
Qed.

Theorem window_tracking (reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->Tables x ->index_message_separation x msg ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->
lexical_frame_calls account_scan_body x Inv2 (listed_builder_call account_scan_remaining_calls) ->
evaluate(account_scan_body,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Inc & T) & Su) & (Slot & Fields) & Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(window_scan_frame reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(account_workspace_frame u v bs tx buf arr msg owns X E Mk)]|exact(index_separation_same_frame u v msg E Su)]|].
split;[split|];[change(gas_cell(state_frame v)tx 16=gas_cell x tx 16);now rewrite E|intros aw H off I;change(gas_cell(state_frame v)aw off=gas_cell x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(state_frame v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,state_frame v=state_frame u ->Inv2 u ->Inv2 v)by(intros u v E [I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:lexical_frame_calls account_scan_body x Inv2 Qz177e.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qz177e.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(enter_observed_call account_scan_body x site caller f args body ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
unfold listed_builder_call in Vec;apply existsb_exists in Vec as(name & Ns & Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)account_vector_targets).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];cbn[account_vector_targets List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in *.
destruct(Frame (state_frame caller)u eq_refl Pre)as((Avail & Su) & Ret & Early).
destruct Avail as(X & Inc & Facts).
destruct(proj1 Facts)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(registered_scan_packet_view u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group & Cat).
pose proof(account_vector_keeps_indexed_storage_registration start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(window_vector reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin & SpanT & Word).
pose proof(account_vector_retains_index_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage u last bs Origin);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(load_table(memory last)tx 40)) by (now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT (conj FloorT (named_storage_coverage_origin u last X X Origin(fun _ _ O=>O) CovIx)))))).
destruct(scan_vector_word_frame start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep & Slot & Fields).
enough(Old:Inv last).
{ split;[exact(Frame last (state_frame last) eq_refl Old)|exact(CF last (state_frame last) eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame (state_frame caller) u eq_refl Pre)Old(CF (state_frame caller) u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk & Buf & Prefix & Index & LC);split;[exact(account_vector_retains_read_mark start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(account_vector_retains_index_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(account_vector_retains_lookup_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(scan_vector_index_separation start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret)) off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L & U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:lexical_frame_calls account_scan_body x Inv2 (fun f=>listed_builder_call Qz1455.scan_readers f ||Qz177e.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(scan_calls_from_writers account_scan_body x Inv2 [] C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2 (state_frame z)z eq_refl).
apply(checked_lexical_frame_control account_scan_body x Inv2 C (fun _=>false) _ Calls ltac:(intros p Bad;discriminate Bad) _ checked_account_scan_writers _ _ _ (lr0 _ _) Run Logic.I).
apply(Frame2 x (state_frame x) eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.

Theorem window_iteration (reserve:word 64->N->Prop) input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached Qz1e.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
sourceBase<=w2n msg ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->Tables x ->
FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation x msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock z ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(state_frame caller) ->Inv(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(state_frame caller) ->Inv(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry x ->evaluate(account_scan_body,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0 & Inc0 & Initial & Mark0);pose proof(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(path_code _ _ (proj1 M) _ _ Sx)as C.
refine(window_tracking reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base (reached_trans _ _ _ _ _ _ Root Sys) Build Scan Range Msg (runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init)) Capture (ex_intro _ X0(conj Inc0(conj Initial Mark0))) Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev [Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||listed_builder_call [strlit "get_code"] f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(enter_observed_call account_scan_body x site caller _ args cmd ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
lookup_merge_table_body Look (function_body guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(account_index_entry_frame start x u (proj1 M) Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(initialized_account_index_observations input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))
as((Tf & Sf) & Obs).
destruct(window_scan_frame reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input & Span & Apart & ReadFloor & CovIx).
destruct(account_workspace_frame x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX & Xb & Xp & IndexCov & LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(window_initialized_account_index_indexed_scan reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init)) Xb Xp Wide IndexCov (conj Input(conj Span(conj Apart (conj eq_refl(storage_index_origin_frame u u eq_refl))))) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))as(_ & Y & Ext & LookupAfter & NewIndexes & Got & NewSpan & NewSep & Eq40 & EndOrigin).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:protected_account_read_mark u bs tx Y)by(destruct MkX as(Key0 & Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _ (Cover h r H R S b0 len Piece))]).
destruct(initialized_account_index_peer input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (Build_record_table 40 52 56 8) ltac:(cbn;tauto) D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))as(_ & Peer).
pose proof(protected_read_mark_observation u fin bs tx msg fence first owns Y (proj1(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)) Peer PrevMk)as Mk.
enough(Old:Inv(state_frame fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia) Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(account_workspace_frame fin (state_frame fin) bs tx buf arr msg owns Y eq_refl (conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(window_scan_frame reserve fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl (conj Got(conj NewSpan(conj NewSep (conj FloorT (named_storage_coverage_origin u fin X0 Y EndOrigin Ext CovIx))))))|exact(index_separation_same_frame fin (state_frame fin) msg eq_refl Sf)]|].
pose proof(scan_observations_trans x u fin tx (index_scan_word owns lo bs arr buf) (scan_observations_same_frame x u tx _ Fr) Obs)as(Dsc & W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold listed_builder_call in Code;apply existsb_exists in Code as(nm & [<-|[]] & E);apply bool_decide_spec in E;subst f.
pose proof(enter_observed_call account_scan_body x site caller _ args cmd ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
lookup_merge_table_body Look (function_body guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X & Inc & T & Mk) & Sc) & (Slot & Fields) & Early).
destruct(window_scan_frame reserve (state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(account_workspace_frame (state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(get_code_preserves_protected_read_mark u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_ & Mf).
destruct(window_code_lookup reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(Done & Origin & NewSpan & Eq40).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:scan_index_separation fin bs).
{ apply(scan_index_separation_from_coverage u fin bs Origin);[|exact(block_pointer_from_runtime fin bs tx msg fence first owns (proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(account_code_retains_index_coverage u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(account_code_retains_index_coverage u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:account_index_tables_covered fin bs (read_mark_regions u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(code_lookup_workspace_coverage u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord (proj1 Tu) LC (fun p len O=>or_introl O) Mf Ev)as FinalCov.
pose proof(code_lookup_index_separation u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu (index_separation_same_frame (state_frame caller)u msg eq_refl Sc) Ev)as Sf.
destruct(code_lookup_scan_words u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' & Fields') & W).
enough(Old:Inv(state_frame fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(read_mark_regions u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(window_scan_frame reserve fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Done(conj NewSpan(conj NewSep (conj FloorT (named_storage_coverage_origin u fin X (read_mark_regions u fin X) Origin (fun _ _ A=>or_introl A) CovIx))))))|exact(account_workspace_frame fin (state_frame fin) bs tx buf arr msg owns _ eq_refl (conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(index_separation_same_frame fin (state_frame fin) msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_ & _ & _ & _ & base & len & Own & Word).
exact(eq_trans(W base len a Own Word (Selected a A))(Early a A)).
Qed.
End Qz30c7.

Module Qz30c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qz17e1 Qz17f9 Qz26fe Qz2ae2 Qz17e5 Qz1e46 Qzd65 Qz8d7 Qz1c3 Qz6aa Qz107e Qz1049 Qz2ae1 Qzd5a Qz1051 Qz8b7 Qz1094 Qzd4 Qz3 Qz1 Qz8d5 Qz450 Qzd62 Qz44f Qz4a Qz23 Qz170b Qz17e0 Qz1782 Qz1458 Qz1802 Qz17fa Qz184 Qz18 Qz107b Qz8e9 Qz17ec Qz2ac Qz5d5 Qzd5d Qz180f ProtectedGlobal Qzcdb Qze1 Qz81 Qz8b8 Qz54 Qzed2 Qz30c2 Qz30c6 Qz30c5 Qz6f5 Qz1801 Qz1783 Qzc54 Qze98 Qzefe Qze3 Qz171c Qze97 Qz5 Qz180e Qz670 Qzc08 Qz1e Qz11bd Qz1803 Qz159 Qzc06 Qzd60 Qz10e4 Qz1155 Qzcee Qzd14.
Open Scope N_scope.

(* Memory kept by the account-index miss path (getter, row72 mark, witness, account allocation) on
   any region set K that is apart from the key buffer, the bs+72 row and the account index. *)

Theorem window_account_miss_keeps (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_window s dir buf tx reserve ->scan_index_separation s bs ->(forall h b len,heap_ptr_at s h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(window_initialized_prior_account_indexed_scan reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (scan_window_frame s g dir buf tx reserve En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(_ & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

pose proof(proj1 Init)as(hs & os & fs & ws & Hs & Als & Ms & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & Wl & Gr & ND & OB).
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:gas_cell s bs 72=Word(table_address q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:heap_ptr_at g hs)by(change(heap_ptr_at(state_frame g)hs);rewrite En;exact Hs).
assert(Cg:code g=guest_table)by(change(code(state_frame g)=guest_table);rewrite En;exact C).
destruct(returning_marked_heap_floor(builder_read_body false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm & Hm & HmB).
assert(KeepM:owns_kept K s m).
{ destruct(block_lookup_frame_reached_read block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2 & fin2 & before & last2 & rv2 & Mk & Entry2 & In2 & Exec2 & Next2 & _ & Visit2 & RunW & Exit2)].
- intros b len c Kb Cc;change(memory(state_frame m)c=memory s c);rewrite Fm;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=guest_table)by(change(code(state_frame en2)=guest_table);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(state_frame g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:leaf_table_slot en2 bs 72(table_address q))by(change(leaf_table_slot(state_frame en2)bs 72(table_address q));rewrite Entry2;change(leaf_table_slot(state_frame g)bs 72(table_address q));rewrite En;exact Slot72).
destruct(returning_block_mark en2 fin2 bs(table_address q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3 & fin3 & v3 & key3 & Entry3 & Exit3 & _ & T3 & K3 & V3 & Body3).
assert(R3:reusable_instance_ready en3 hs q)by(exact(reusable_ready_frame en2 en3 hs q Entry3(reusable_ready_frame g en2 hs q Entry2(reusable_ready_frame s g hs q En Rq)))).
assert(H3:heap_ptr_at en3 hs)by(change(heap_ptr_at(state_frame en3)hs);rewrite Entry3;change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(state_frame en3));rewrite Entry3;change(mapped(state_frame en2));rewrite Entry2;change(mapped(state_frame g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->contained_word b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _).
exact(reusable_set_segment en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(apart_as_segments K q)Kq b len Kb)Cc). }
assert(He2:heap_ptr_at en2 hs)by(change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
destruct(returning_marked_heap_floor(function_body guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb & Hf2 & HbB).
assert(Hb:heap_ptr_at before hb)by(change(heap_ptr_at(state_frame before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=guest_table)by(exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached Qz1e.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit2)as TimeW;change(evaluate(builder_read_body false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->contained_word b len c ->memory last2 c=memory before c).
{ intros b len c Kb (C1 & C2);destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & B4).
assert(Lo1:w2n nib+64<=w2n c /\w2n sponge_frontier<=w2n c)by(unfold lo in B4;lia).
apply(witness_word_kept before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(state_frame m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(state_frame before)c=memory s c);rewrite Next2;change(memory(state_frame fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(state_frame en3)c=memory s c);rewrite Entry3;change(memory(state_frame en2)c=memory s c);rewrite Entry2;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM & hp2 & parts & records & zones & old & fresh & ai & Ptr & Dir & B & T & G2 & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & _).
assert(hp2=hm)by(unfold heap_ptr_at in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' & _ & _ & _ & Hm' & AlM & _).
assert(hm'=hm)by(unfold heap_ptr_at in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:builder_index_origin s m)by(exact(builder_index_origin_trans s g m(builder_index_origin_frame s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0 & H0 & R0 & N0).
assert(h0=hs)by(unfold heap_ptr_at in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:heap_ptr_at a hm)by(change(heap_ptr_at(state_frame a)hm);rewrite After;exact Hm).
assert(RA:instance_ready a hm ai)by(change(instance_ready(state_frame a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address ai)))by(change(FLOOKUP(globals(state_frame a))(builder_index_name false)=Some(ValWord(table_address ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,with_builder_buffer K buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hm).
{ intros b len [Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _);lia|unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia]. }
destruct(index_allocation_updates_row_origin start a z hm ai buf ret K M(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top & arrays & _ & _ & _ & _ & _ & _ & KeepZ).
intros b len c Kb Cc.
change(memory(state_frame t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold segment_apart in Sa;lia].
change(memory(state_frame a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
Theorem window_account_index_keeps (reserve:word 64->N->Prop) input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x (function_body guestFn_idx_start_account) en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->(forall h b len,heap_ptr_at en h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at en h ->reusable_instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at en h ->instance_ready en h r ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate((function_body guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en /\be a=be en /\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(SameFr:forall a b,state_frame b=state_frame a ->Same a ->Same b).
{ intros a b E (G & Dm & Bm & Mm);split;[intro gk;change(FLOOKUP(globals(state_frame b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(state_frame b)=memaddrs en);rewrite E;exact Dm|split;[change(be(state_frame b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(state_frame b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
(* entry facts: the bs+72 row and the account index sit apart from the key buffer *)
pose proof Initial as(Ren & SpanEn & SepEn & _ & _).
pose proof(proj1 Ren)as(hen & os & fs & ws & Hen & _ & Mx & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & _).
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,instance_segments q c w ->segment_apart c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold segment_apart in *;lia. }
destruct(proj2 Ren)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & _ & ReadyAI & _ & BufAI & _).
assert(hc=hen)by(unfold heap_ptr_at in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a ->
(forall h b len,heap_ptr_at a h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) /\
(forall h r,heap_ptr_at a h ->reusable_instance_ready a h r ->gas_cell a bs 72=Word(table_address r) ->apart_from K r) /\
(forall h r,heap_ptr_at a h ->instance_ready a h r ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r)).
{ intros a (Ga & Da & Ba & Ma).
assert(HA:forall h,heap_ptr_at a h ->h=hen)by(intros h H;unfold heap_ptr_at in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq & Wq & Wideq & Cq).
assert(Rqa:reusable_instance_ready a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(reusable_contents_frame en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:gas_cell a bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply Ma;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(reusable_address_unique a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(gas_cell en bs 72=Word(table_address q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La & Wa & Widea & Ca).
assert(Raa:instance_ready a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(table_contents_frame en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold segment_apart in A;destruct C;lia. }
assert(r=ai).
{ apply(reusable_address_unique a hen hen r ai(fresh_instance_is_reusable a hen r R)(fresh_instance_is_reusable a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }

cut(owns_kept K en(state_frame t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(builder_index_miss_post false en buf(fun a=>Pre a /\Same a)(fun a=>owns_kept K en a)_ Me _ _ t ret KB
(conj(Fr en _ (Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _ (Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a (_ & (_ & _ & _ & Ma)) b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold segment_apart in A;destruct C;lia.
- intros p a b Piece Reach Key Ev (Ta & Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev)as(Loc & Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _ (Id b));destruct(SameFr (state_frame a)a (eq_sym(Id a))Sa0)as(Ga & Da & Ba & Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db & _ & Bb & _).
split;[intro gk;rewrite <-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _ (routine_keeps_global_sound gk 5) p _ a b _ (proj1 Ma) Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(window_account_index_key_indexed_scan reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key (Ta & Sa0) Ev.
pose proof(SameFr (state_frame a)a (eq_sym(Id a))Sa0)as Sa.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached (function_body guestFn_idx_start_account) en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa1).
pose proof(Moved a Sa)as(MB & M72 & MAI).
pose proof(window_account_miss_keeps reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide (fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N)) Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold segment_apart in A;destruct C;lia.
Qed.
End Qz30c8.

Module Qz30c9.
Import Qz30bf Qz30c1 Qz54.
Import Qz30be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import words alignment.
Import Qz17e1 Qz15b7 Qzd65 Qzdef Qz2ab2 Qz1c3 Qz6aa Qz107e Qzd5a Qz1051 Qz8b7 Qz1094 Qz11e5 Qzd4 Qz3 Qz17c Qz17cc Qz17d3 Qz1edc Qz1 Qzd62 Qz44f Qz4a Qz23 Qz170b Qz116c Qz18 Qzdf7 Qz8e9 Qzc0c Qz2ac Qz5d5 Qz673 Qzd5d Qze1 Qz81 Qzed2 Qz30c2 Qz30c3 Qz30c7 Qz30c8 Qz30c6 Qz6f5 Qz1801 Qz16af Qz1783 Qzc54 Qze98 Qze3 Qze99 Qze97 Qz5 Qz2b14 Qz2aeb Qz2ab1 Qz180e Qz15b8 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz11bd Qz1803 Qz181a Qz6a5 Qz628 Qz5ff Qz159 Qzd60 Qz26fa Qz8c5 Qz10e4 Qz15ba Qz1189.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qz17c.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_snapshot {F}(s t:state 64 F)bs tx :=
block_scan_snapshot s t bs /\mark_step s t bs tx.

Lemma account_snapshot_start {F}(s:state 64 F)bs tx:account_snapshot s s bs tx.
Proof. exact(conj(block_snapshot_start s bs)(mark_step_frame s s bs tx eq_refl)). Qed.

Lemma account_snapshot_frame {F}(s u v:state 64 F)bs tx:
state_frame v=state_frame u ->account_snapshot s u bs tx ->account_snapshot s v bs tx.
Proof.
intros E (B & M);exact(conj(block_snapshot_frame s u v bs E B)
(mark_step_trans s u v bs tx M(mark_step_frame u v bs tx E))).
Qed.

Lemma account_snapshot_trans {F}(s u v:state 64 F)bs tx:
account_snapshot s u bs tx ->account_snapshot u v bs tx ->account_snapshot s v bs tx.
Proof.
intros(B & M)(C & N);exact(conj(block_snapshot_trans s u v bs B C)(mark_step_trans s u v bs tx M N)).
Qed.

(* The scan may replace the block read mark and the code mark.  Neither
   can be the outer storage table bound at tx+32. *)

Theorem window_protected_step (reserve:word 64->N->Prop) {F}(u v:state 64 F)bs tx buf arr dir hu os fs:
memaddrs v=memaddrs u ->be v=be u ->heap_ptr_at u hu ->
List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])os ->List.Forall2(represents_block_row u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready u hu r) ->
w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,heap_ptr_at v h ->w2n hu<=w2n h) ->
owns_kept(scan_kept u bs tx(os++fs))u v ->storage_index_origin u v ->
named_storage_window v dir buf tx reserve ->w2n tx<=w2n(load_table(memory v)tx 40) ->
(forall h r,heap_ptr_at v h ->reusable_instance_ready v h r ->table_address r=load_table(memory v)bs 72 ->instance_ready v h r) ->
scan_index_separation v bs ->
storage_index_protected u bs tx buf arr ->storage_index_protected v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0 & H0 & G0 & I0).
assert(h0=hu)by(unfold heap_ptr_at in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1 & S2 & S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:load_table(memory v)bs 72=load_table(memory u)bs 72).
{ change(theWord(gas_cell v bs 72)=theWord(gas_cell u bs 72));f_equal;apply(kept_gas_cell u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:load_table(memory v)tx 40=load_table(memory u)tx 40).
{ change(theWord(gas_cell v tx 40)=theWord(gas_cell u tx 40));f_equal;apply(kept_gas_cell u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
(* a kept row of u is a ready instance at v *)
assert(KeptReady:forall r,List.In r(os++fs) ->table_address r<>load_table(memory u)bs 72 ->table_address r<>load_table(memory u)tx 40 ->reusable_instance_ready v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
(* the row at v for a spec is the u row for that spec, unless it sits at one of the two changed slots *)
assert(Same:forall base specs rows p spec len,(base=bs /\len=80 \/base=tx /\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->
List.Forall2(represents_block_row u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->
List.In spec specs ->represents_block_row v base spec p ->reusable_instance_ready v hv p ->
table_address p<>load_table(memory v)bs 72 ->table_address p<>load_table(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(row_binding_member u base specs rows spec Rows Ins)as(pre & r & post & Eq & Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_ & Gp) & _);destruct Rr as((_ & Gr) & _).
assert(Cell:gas_cell v base(record_offset spec)=gas_cell u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)];
[apply(kept_gas_cell u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(kept_gas_cell u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply word_value_eq in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(reusable_address_unique v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p & In & PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(table_address p=load_table(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(table_address p=load_table(memory v)tx 40))as[E40|N40].
{ pose proof(reusable_segment_above_address v hv p b len Rp PS)as Above.
pose proof(proj1(proj2(Span hv ix Hv G' I' c k Sg)))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(forall2_in_right _ _ _ _ B' In)as(spec & Is & Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))block_offsets Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(forall2_in_right _ _ _ _ T' In)as(spec & Is & Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))tx_offsets Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.

Theorem window_vector_call_protected_tx72_outer (reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
window_scan_state reserve z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
storage_index_protected u bs tx buf arr ->(transaction_outer_words u z tx /\account_snapshot u z bs tx) /\storage_index_protected z bs tx buf arr /\(forall a,contained_word tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rz as(InputZ & SpanZ & SepZ & FloorZ & _).
destruct(window_vector reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin & _ & _).
pose proof(registered_fresh72 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Fresh.
destruct Input as(Runtime & Cat).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(reusable_rows_unique u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(reusable_rows_unique u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs & Trr & _).
assert(Kept:owns_kept(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',heap_ptr_at z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold heap_ptr_at in Pt,P';rewrite Pt in P';injection P' as <-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(MarkStep:mark_step u z bs tx).
{ refine(mark_step_header u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept _ _).
- intros r Ir;exact(Fresh hp r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r Ir _ a C;exact(Keep _ _ a (Sep r(in_or_app _ _ _(or_introl Ir)) _ _ (or_introl(conj eq_refl eq_refl))) C). }
split;[split;[exact(scan_kept_outer u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)|exact(conj(block_snapshot_kept u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept) MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(window_protected_step reserve u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia) ltac:(lia) Grows Kept Origin SpanZ FloorZ
(registered_fresh72 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ) SepZ P).
Qed.

Theorem window_get_code_call_protected_tx72_outer (reserve:word 64->N->Prop) input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
window_scan_state reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
storage_index_protected u bs tx buf arr ->(transaction_outer_words u fin tx /\account_snapshot u fin bs tx) /\storage_index_protected fin bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(window_code_lookup reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=block_key_address bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold segment_apart in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(code_lookup_physical_frame u fin hu tx key q rv Mu H A L Sk ltac:(lia) ltac:(lia) Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).
assert(Q40:table_address q=load_table(memory u)tx 40).
{ destruct Slot as(_ & G40);change(gas_cell u tx 40=Word(table_address q))in G40;change(table_address q=theWord(gas_cell u tx 40));rewrite G40;reflexivity. }
assert(Kept:owns_kept(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r & Ir & N72 & N40 & S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold segment_apart;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold segment_apart;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr & Wr & Wide & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Lr Wide b0 len S)as(B1 & B2 & B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+ pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold segment_apart in *;lia.
+ refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',heap_ptr_at fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold heap_ptr_at in Pt,P';rewrite Pt in P';injection P' as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(MarkStep:mark_step u fin bs tx).
{ refine(mark_step_header u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(lia) Kept _ _).
- intros r Ir;exact(registered_fresh72 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong hu r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r J N40 a C.
assert(Ir:List.In r(os++fs))by(apply in_or_app;now left).
assert(S:instance_segments r(table_address r)88)by(left;auto).
assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr & Wr & Wide & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Lr Wide (table_address r) 88 S)as(B1 & B2 & B3).
apply(Keep (table_address r) 88 a B1 B2 B3);[|intros c w Sc|exact C].
+ pose proof(proj2(proj1 Gr r Ir')key 64 (table_address r) 88 KeyOwn S)as Ap;unfold segment_apart in *;lia.
+ refine(proj2 Gr q r Iq Ir' _ (table_address r) 88 c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
split;[split;[exact(scan_kept_outer u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)|exact(conj(block_snapshot_kept u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept) MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(window_protected_step reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia) ltac:(lia) Grows Kept Origin SpanF FloorF
(registered_fresh72 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF) SepF P).
Qed.

Theorem window_idx_call_protected_tx72_outer (reserve:word 64->N->Prop) input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x(function_body guestFn_idx_start_account)u ->
FLOOKUP(globals u)builder_key=Some(ValWord buf) ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered u bs X ->
window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->index_message_separation u msg ->evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
window_scan_state reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
storage_index_protected u bs tx buf arr ->(transaction_outer_words u fin tx /\account_snapshot u fin bs tx) /\storage_index_protected fin bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rf as(InputF & SpanF & SepF & FloorF & _).
assert(Initial:registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X u dir packet) /\ named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory u)tx 40 /\storage_index_origin u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(storage_index_origin_frame u u eq_refl))))).
destruct(window_initialized_account_index_indexed_scan reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)
as(MarkStep & Y' & _ & _ & _ & (_ & _ & _ & _ & Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).
destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(hc=hu)by(unfold heap_ptr_at in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(reusable_rows_unique u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(reusable_rows_unique u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(row_binding_member u bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:table_address q=load_table(memory u)bs 72).
{ destruct Slot72 as(_ & G72);change(gas_cell u bs 72=Word(table_address q))in G72;change(table_address q=theWord(gas_cell u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hu /\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr & Wr & Wide' & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Lr Wide' b len S)as(B1 & B2 & B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold segment_apart in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,heap_ptr_at u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n sponge_frontier)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->segment_apart b len buf 64).
{ intros b len [(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];unfold segment_apart;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold segment_apart in Ap;lia. }
assert(K72:forall h r,heap_ptr_at u h ->reusable_instance_ready u h r ->gas_cell u bs 72=Word(table_address r) ->apart_from K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(reusable_address_unique u hu hu r q R(Rd q Iq));rewrite Q72;change(table_address r=theWord(gas_cell u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq & _).
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & N72 & _ & S)]].
- unfold segment_apart;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,heap_ptr_at u h ->instance_ready u h r ->FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(reusable_address_unique u hu hu r ai(fresh_instance_is_reusable u hu r R)(fresh_instance_is_reusable u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w [Kb|Bf] Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold segment_apart in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n sponge_frontier)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(window_account_index_keeps reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(returning_marked_heap_floor(function_body guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top & Pt & GrowT).
assert(Grows:forall h',heap_ptr_at fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold heap_ptr_at in P';rewrite Pt in P';injection P' as <-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(w2n_lt fence).
split;[split;[exact(scan_kept_outer u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)|exact(conj(block_snapshot_kept u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept) MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(window_protected_step reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia) ltac:(lia) Grows Kept Origin SpanF FloorF
(registered_fresh72 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF) SepF Prot).
Qed.
End Qz30c9.

Module Qz30ca.
Import Qze98.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qz6aa Qzd4 Qz2b35 Qzc0c Qz30be Qz2c35 Qz17e4 Qz5 Qz2ab1 Qzc08 Qz271e Qz6a5 Qz10e4.
Import Qz30bf Qz30c9 Qz11bd Qz4a Qzc06 Qzf0d Qz670 Qze97 Qzed2 Qz159 Qzc09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma sparse_account_snapshot {F}(t before:state 64 F)bs tx h os:
memaddrs before=memaddrs t ->be before=be t ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
(forall i,i<=48 \/ i=72 ->gas_cell before bs i=gas_cell t bs i) ->
(forall q,List.In q os ->reusable_instance_ready t h q /\owns_kept(instance_segments q)t before) ->
account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep.
split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slots;[exact Name|left;cbn[block_rows List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate]|].
destruct(source_forall2_left _ _ _ Bl spec (in_or_app _ _ _(or_introl J)))
as(q & I & (_ & Field) & _).
rewrite Name in Field;injection Field as Addr.
destruct(Keep q I)as(Q & Same).
assert(q=r).
{ refine(unchanged_row_header_identity origin t hp h r q
(fresh_instance_is_reusable origin hp r R) Q (eq_sym Addr) _).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Same b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell t bs 72=panSem.Word(table_address q))in Field.
rewrite Slots,Field in Name by lia;injection Name as Addr.
destruct(Keep q I)as(Q & Same).
assert(r=q).
{ refine(unchanged_row_header_identity t before h hp q r Q
R (eq_sym Addr) _).
intros a C;exact(Same _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;refine(Prev hp q _ Field b len Seg Early).
destruct R as(Base & Width & Stride & Contents).
split;[exact Base|split;[exact Width|split;[exact Stride|]]].
refine(reusable_contents_frame before t hp hp _ _ _ (table_lanes q) _ Contents
(N.le_refl _) Width eq_refl (eq_sym Dom)(eq_sym Byte) _).
intros p k a Piece C;exact(eq_sym(Same p k a Piece C)).
Qed.

Lemma kept_account_snapshot {F}(t before:state 64 F)bs tx h os:
memaddrs before=memaddrs t ->be before=be t ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
(forall i,i<=72 ->gas_cell before bs i=gas_cell t bs i) ->
(forall q,List.In q os ->reusable_instance_ready t h q /\owns_kept(instance_segments q)t before) ->
account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep;exact(sparse_account_snapshot t before bs tx h os Dom Byte Bl
(fun i J=>Slots i ltac:(lia)) Keep).
Qed.
End Qz30ca.

Module Qz30cb.
Import Qz1b9 Qz10 Qzc.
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
Import HostMemory.
Import Qz1ab1 Qz2171 Qz2172 Qz2176 Qz1682 Qz2170 Qz1736 Qz2090 Qz8b7 Qz46c Qz46d Qz17c Qz1 Qz1386 Qz1a9 Qz1b3 Qz1b4 Qz1b0 Qz152c Qz1aac Qz1aad Qzd52 Qzf46 Qz1321 Qzf Qz18 Qz1da Qz2ac Qz15af Qz81 Qz54 Qz30bc Qz234d Qz30bd Qz1726 Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz6ac Qzc49 Qz159 Qz1b71.
Import Qz30ca Qz30c9 Qzf0d Qze99 Qze97 Qz4a Qzd4 Qzc08 Qz670 Qzd65 Qzdef Qzd5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma heap_interval_accounts {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b k,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall top a,heap_ptr_at s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->outside_ancestor bs a ->
sk_safe bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & Gr & _)
Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(sparse_account_snapshot s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold gas_cell;apply(W hp _ H);unfold outside_ancestor,sk_safe;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q (in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q & Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo & _ & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Lo Wide b k Seg)as(B & Size & End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Key:owns(block_key_address bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold contained_word in Cell;unfold segment_apart in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold outside_ancestor,sk_safe;lia.
Qed.

Lemma interval_accounts {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b k,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->outside_ancestor bs a ->
sk_safe bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(heap_interval_accounts s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp & os & fs & ws & H & A & Max & _).
intros top a P Low End;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End Qz30cb.

Module Qz30cc.
Import Qz2151 Qz30cb Qz30c9 Qz30b8 Qzc08 Qz159.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz1cfe Qz20f7 Qz269e Qz21c0 Qz1f0e Qz8b7 Qz3 Qz17c Qz1 Qz1c21 Qz2ee Qz1a9 Qz480 Qzd52 Qz473 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz308e Qz30b5 Qz1576 Qz165f Qz1828 Qz5 Qzc Qz1577 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cells.
Context (tag:storage_pin)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>pinned_bundle tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma pin_world_snapshot (x y:S) hp:
Pin x ->heap_ptr_at x hp ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
Qz30c9.account_snapshot x y bs tx.
Proof.
intros (_ & item & address & inner & (Placed & Cache) & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) H Dom B Keep.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
refine(heap_interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom B _).
intros h a Ph Low End _ _;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;apply Keep;lia.
Qed.

Lemma pin_low_snapshot (x y:S):
Pin x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
Qz30c9.account_snapshot x y bs tx.
Proof.
intros (_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _) Dom B Keep.
refine(interval_accounts x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first _ RM (fun _ _ W=>W) Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.

Lemma pin_refund_snapshot (x y:S):
Pin x ->refund_path x y ->Qz30c9.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x /\be y=be x).
{ clear Seed;induction Path as[u v (_ & D & B & _)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(pin_low_snapshot x y Seed (proj1 E)(proj2 E)(refund_below_scratch x y Path)).
Qed.
End Cells.
End Qz30cc.

Module Qz30cd.
Import Qz30cc Qz30c9.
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
Import Qz2544 Qz2345 Qz182f Qz25ba Qz1c32 Qz216d Qz8b7 Qzd4 Qz3 Qz1 Qz325 Qz4a Qzde Qz1864 Qz8b1 Qzd52 Qz18 Qz1c51 Qz81 Qz2348 Qz308e Qz30b5 Qz5 Qzddd Qz22e7 Qz4f.
Import Qz30b9 Qz30b8 Qzc08 Qz30b7 Qz1c09 Qz21ab.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).

Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma bundle_heap_frame (x y:T) bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
table_heap_frame x y hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys (R & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(owning_heap_frame x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(cache_heap_step x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop
Placed Prefix H T0 Al Span Keys D B W).
- refine(rows_heap_step x y hp stop bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (pin_floor tx cacheTag) L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.

Definition publish_storage (en:T) child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=
forall x y rv hp len key,
reached Qz325.finish_body en (function_body guestFn_set_code)x ->
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) ->mapped x ->active_child x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
gas_cell x child 160=panSem.Word(n2w 0) ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->has_word x(strlit "addr")key ->
gas_cell x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
preserves_reservations en x bs tx msg fence first ->caller_table_links x ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot x y bs tx.

Lemma returned_deposit_bundle (en mid:T) child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->active_child en child ->frame_record child ->caller_table_links en ->
returned_deposit en en mid child message ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
publish_storage en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,pinned_bundle cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(returned_setter en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

assert(Pass:preserves_reservations en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(reserved_tables_across_fresh_region en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I) Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(bundle_heap_frame en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax (proj2 Safe (strlit "scratch_ptr") ltac:(cbn;tauto)) Zero Code Len Addr Cell Msg Small Bound Pass
(payment_runtime_frame en x bs tx msg fence first X _ _ R Step Links) Body Sx)as(ws1 & kb1 & Sy & Sxy).
exists ws1,kb1;split.
2:{ refine(account_snapshot_trans en x mid bs tx _
(account_snapshot_trans x y mid bs tx Sxy
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B
(fun a _=>f_equal (fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx
(fun a _=>W0 a)). }
refine(pinned_operand cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal (fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End Qz30cd.

Module Qz30ce.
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
Import Qzd65 Qz1c09 Qz262a Qz20f7 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qz308e Qz1432 Qze99 Qzf0d Qz5 Qz670 Qz159 Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table evaluate.
Import ListNotations.

Lemma larger_heap_same_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Grow (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Lemma world_bundle (x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem
(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & Apart).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:runtime_lookup_layout z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(larger_heap_same_rows x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X (proj1 Span) Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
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
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first (pin_floor tx cacheTag) hp old fresh warm items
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
End TrackCache.
End Qz30ce.

Module Qz30cf.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem root_optional_cache input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz1e.entry_call start main sys ->
reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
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
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold Qzd4.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz23.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O ws s t).
{ destruct Mode as[(Kp & Kb)|(Kp & Kb)].
- exact(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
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

Theorem dispatch_optional_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(root_optional_cache input ctxt initial k frame_dispatch_call sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt initial k sys p u D Sys) Sys).
Qed.
End Qz30cf.

Module Qz30d0.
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
Import Qz1c5b Qz2ef Qz1c6 Qz2409 Qz2126 Qz20f7 Qz218c Qz25ee Qz2402 Qz1c32 Qz3 Qz1 Qz25c2 Qz450 Qz44f Qz184e Qz1a9 Qzd52 Qz18 Qz186f Qz185f Qz185e Qze7 Qz1c4f Qz2ac Qz5d5 Qz64 Qz81 Qz11c8 Qz54 Qz30cf Qzbfc Qz906 Qz203d Qze3 Qz5 Qzab5 Qz1e.
Import Qz1eed Qz17c.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Theorem root_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E (Pl & Rows);exact(conj(placed_frame_eq a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(rows_frame_step a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key /\account_block_key en bs key \/
table_resident_key_at en tx 8 20 key /\table_resident_key_at en bs 72 20 key).
{ destruct Mode as[(Phase & Block)|(Phase & Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(account_block_key_frame_k s en bs key E Block)).
- right;exact(conj(table_resident_key_frame s en tx 8 20 key E Phase)(table_resident_key_frame s en bs 72 20 key E Block)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place & Cache) & Rows).
split.
- exact(root_optional_cache input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys (Qze3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key ModeE (Ad _ Addr) Cache Place).
- destruct ModeE as[(Tx & Bs)|(Tx & Bs)].
+ exact(optional_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qze3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows).
+ exact(resident_rows input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D (Qze3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge B After key Tx Bs (Ad _ Addr) Rows). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place & Cache) & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & warm & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site H A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(cache_placed_slab b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(cache_prefix_heap_only b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span
(empty_globals b u (path_mapped _ _ _ _ Map Site) Empty) Dom By Keep). }
exact(rows_heap_step b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc
(fun k I=>empty_globals b u (path_mapped _ _ _ _ Map Site) Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate)) B After).
Qed.

Theorem dispatch_getter_rows_placed input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first /\floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=frame_dispatch_call in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->
(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(root_getter_rows_placed input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb
D (fun p u=>dispatch_nibble_origin input ctxt s0 k sys p u D Sys) Map Sys).
Qed.
End Qz30d0.

Module Qz30d1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e51 Qz10d5 Qzd54 Qz17c Qz450 Qz23 Qz6ad Qzd52 Qzcca Qz18 Qzdf7 Qz8eb Qze1 Qz81 Qze97 Qz5 Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem attempt_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail d ->reached initialized_attempt_tail d body en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
w2n(block_key_address bs)+64<=w2n log /\storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(initialized_tail_journal start d M (Qz450.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(Qzcca.initialized_block_key_address input ctxt s0 k d D Visit)as(base & BG & K).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
pose proof(block_key_above_record bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End Qz30d1.

Module Qz30d2.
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
Import ListNotations.
Import Qz1c5b Qz229a Qz2434 Qz2629 Qz2437 Qz261c Qz2453 Qz2424 Qz20f7 Qz2244 Qz22eb Qz220e Qz182f Qz26b4 Qz2151 Qzd54 Qz8b7 Qz3 Qz1eb6 Qz1 Qz24f7 Qz44f Qz1a9 Qz23 Qz12a0 Qz18 Qz186f Qz185f Qz185e Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qz55 Qz300d Qz30d0 Qz30ba Qz308e Qz30ce Qz203d Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2.
Import Qz30d1 Qz1ef9 Qz17c Qz6ad Qze2e Qz927 Qz8e9 Qz8e8 Qzab6 Qz152b Qz876 Qz32a Qze1.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).

Theorem attempt_nonce_bundle sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as C.
assert(Origin:forall p u,reached initialized_attempt_tail d p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ s C (proj2 ws_pointer_after_init) Rd))in Ws.
destruct(initialized_attempt_witness_cache input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(attempt_table_bounds input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd (proj1 I) J)as(High & Order & _ & Before & After & _).
pose proof(indexed_transfer_lookup s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Created). }
assert(Both:Tables z /\preserves_reservations g z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(separated_creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(created_key_keep g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
split;[exact(Keep sel RT)|].
pose proof(indexed_transfer_lookup g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ account_block_key g bs ca \/
table_resident_key_at g tx 8 20 ca /\table_resident_key_at g bs 72 20 ca).
{ destruct(readable_key_reads bs tx msg fence first g ca Kg (proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(key_facts_of_lookup g bs tx ca (proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(root_getter_rows_placed input ctxt initial k lower initialized_attempt_tail d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items ca val ws item kb
D Origin Map Root (reached_trans _ _ _ _ _ _ Rd At) U P (conj Place Rows) Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(created_key_keep z u _ _ _ _ _ _ (fun X H=>proj1(relocation_heap z u _ _ _ _ _ hp top Frame X H)) Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(reached_keeps_key _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(attempt_table_bounds input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Bu:pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(world_bundle cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At) Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & Move & _ & Early).
split;[exact(Move sel RT)|].
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(commit_layout_local bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) boot u last v ca inner ws item kb
Map (reached_trans _ _ _ _ _ _ Root Path) Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend & Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(cache_placed_slab u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.



End TrackCache.
End Qz30d2.

Module Qz30d3.
Import Qz1342.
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
Import Qzd65 Qzd4 Qz3 Qz1 Qz1665 Qz4a Qz18 Qz30ca Qz30c9 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Journal writers update one transaction table. Its siblings need the
   original node words even if insertion relocates the destination. *)
Lemma nonblock_mutation_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (access:bool) sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp (if access then message_access_rows else tx_rows) ->
gas_cell s (if access then msg else tx)(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=table_address item).
{ destruct access.
- destruct(row_binding_member _ _ _ _ sp Warm Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item & It & ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite <-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
contained_word b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:apart_from (fun x n=>x=b /\n=len) item).
{ intros x nn c k (-> & ->);apply Apart. }
exact(reusable_set_segment s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(apart_as_segments _ _)A b len (conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(runtime_delete_writes s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold contained_word,segment_apart in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>proj2(proj1 Group item In)b len c k Ob) Cell). }

refine(kept_account_snapshot s t bs tx hp old D B Block _ _).
- intros i J;unfold gas_cell;apply(Owned bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:table_address item<>table_address r).
{ rewrite <-app_assoc in ND;exact(not_eq_sym(distinct_parts old (fresh++warm) r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma tx_mutation_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
exact(nonblock_mutation_snapshot s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End Qz30d3.

Module Qz30d4.
Import Qz30d3 Qz30c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c3 Qzd65 Qz6aa Qzd4 Qz3 Qz1 Qz4a Qz184 Qz18 Qz67 Qzf19 Qz54 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz4f.

Open Scope N_scope.

Import Qz1281 Qz1294.

Theorem transaction_read_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->Qz30c9.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first row _ rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G) Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End Qz30d4.

Module Qz30d5.
Import Qz1379 Qz1378.
Import Qze99.
Import Qz3.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzc09 Qz6aa Qzd4 Qz4a Qz2b35 Qzc0c Qz54 Qzed2 Qz1342 Qze97 Qz5 Qz2ab1 Qz670 Qzc08 Qz11bd Qz271e Qz6a5 Qz8c5 Qz10e4.
Import Qz30bf Qz30be Qz30c9 Qzd65 Qzf84 Qzf83 Qzebc Qzefe Qz159 Qzc06 Qzd60 Qz18 Qz1 Qz81 Qzed5 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Only the read mark can move. Every other block row is a peer,
   even when this operation allocates a new backing array. *)
Lemma block_set_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address r) ->truncate_row s hp r ->
(supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) \/ resident_read_key hp r key) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros (h & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & _ & Group & ND & Bounds)
Ptr Slot Tr Rel M T K V Run.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(gas_cell s bs 72=Word(table_address q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(reusable_address_unique s hp hp r q (proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,message_table_regions bs pl rows n bo arr tx log builder fence first b k ->
contained_word b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1 Tr) Ptr Lim M T K V Run b k a Low Size End
(proj1(apart_as_segments _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(block_snapshot_kept s t bs tx hp old fresh warm Bl Tx
(fun item J=>proj1(proj1 Group item (in_or_app _ _ _(or_introl J)))) ND Fit _).
intros b k a [(-> & ->)|[(-> & ->)|(item & J & Ne & _ & Seg)]] Cell.
+ apply(Keep bs 80);[left;left;left;auto|exact Cell].
+ apply(Keep tx 72);[left;right;auto|exact Cell].
+ change(table_address item<>theWord(gas_cell s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base & _ & Str & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Str b k Seg)as(Low & Size & End).
apply(reusable_set_segment s t hp r key value ret (proj1 Tr) Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(apart_as_segments _ _)(proj2 Group r item InQ A (not_eq_sym Ne))b k Seg).
- assert(Field:gas_cell t bs 72=Word(table_address r)).
{ rewrite <-Slot;unfold gas_cell;apply(Keep bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Shape:truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(public_set_supported_key s t hp r key (Word value) ret Tr Ptr Al Lim Public M T K V Run).
- exact(resident_query_truncate_result s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape
as[Same|(ns & ord & stop & _ & _ & Grown)].
+ exact(mark_step_growth s t bs tx hp hp r r (proj1 Tr) Slot (proj1 Same) Field ltac:(lia) eq_refl (or_introl eq_refl)).
+ exact(mark_step_growth s t bs tx hp stop r (relocated_row r hp ns ord) (proj1 Tr) Slot (proj1 Grown) Field ltac:(lia) eq_refl (or_intror(N.le_refl _))).
Qed.
End Qz30d5.

Module Qz30d6.
Import Qz203d Qz1379.
Import Qzc06.
Import Qz184.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz1296 Qz1297 Qz1281 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qzcdb Qz81 Qz54 Qze97 Qz5 Qz6a5 Qz1295 Qz4f.

Open Scope N_scope.

Import Qz30d5 Qz30d4 Qz30c9 Qz185f Qz8d5 Qz4a Qzebc Qzf83 Qz1293 Qzc08 Qz670 Qzd4 Qzd65 Qz8c5 Qz159.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

Lemma mark_block_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
(account_block_key s bs key \/table_resident_key_at s bs 72 20 key) ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address item) /\
truncate_row s hp item /\ (supported_set_key(table_address item)(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))key hp(table_bytes item) \/resident_read_key hp item key)).
{ destruct Phase as[Phase|(hp & item & P & S & R & Size & Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp & item & P & S & R & Size) & Above & Fit)|(hp & item & P & S & R & Size & Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp & item & Ptr & Slot & Row & Rel).
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(account_snapshot_frame s fin t bs tx Exit _).
refine(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _).
exact(block_set_snapshot en fin bs pl rows n bo arr tx log builder msg fence first hp item key (n2w 1) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Pe Field
(truncate_row_frame s en hp item Entry Row) Rel Me T Key V Body).
Qed.

Theorem lookup_snapshot {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qz30c9.account_snapshot x y bs tx) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Qz30c9.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(account_snapshot_frame s s t bs tx Frame(account_snapshot_start s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0075.Qz185f.account_block_key_frame s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(account_snapshot_frame s done_ t bs tx Exit _).
refine(account_snapshot_trans s before done_ bs tx _ (Witness before done_ ret AtWitness Tb Read)).
refine(account_snapshot_frame s marked before bs tx Next _).
refine(account_snapshot_trans s mark marked bs tx
(account_snapshot_frame s s mark bs tx Entry(account_snapshot_start s bs tx)) _).
exact(mark_block_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first key value
Tm (or_introl(ProofBatch0075.Qz185f.account_block_key_frame s mark bs key Entry Phase)) Mm Key Write).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Theorem optional_snapshot {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qz30c9.account_snapshot x y bs tx) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Qz30c9.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(ProofBatch0075.Qz185f.account_mark_keeps_block_key s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
pose proof(transaction_read_snapshot s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables (or_introl eq_refl) Ms Addr Mark)as Su.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(account_snapshot_frame s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(ProofBatch0075.Qz185f.account_mark_keeps_block_key mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (ProofBatch0075.Qz185f.account_block_key_frame u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
refine(account_snapshot_frame s last t bs tx Exit _).
refine(account_snapshot_trans s marked last bs tx _
(lookup_snapshot root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)).
refine(account_snapshot_trans s mark marked bs tx (account_snapshot_frame s u mark bs tx Entry Su) _).
exact(transaction_read_snapshot mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Rm (or_introl eq_refl) Mm AddrM MarkM).
Qed.
End Qz30d6.

Module Qz30d7.
Import Qz22f3 Qz203d Qz30d4 Qz6a5 Qz2244 Qz22eb Qz12bc.
Import Qz159.
Import Qz30d6 Qz30cb Qz30c9 Qzd65 Qz4a Qzf19 Qz8d7.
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
Import Qz1c5b Qz217f Qz2124 Qz1f10 Qz3 Qz1 Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz12ad Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem get_account_snapshot_mode input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(All:R t /\Qz30c9.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>R u /\Qz30c9.account_snapshot s u bs tx)
D Visit(reached_root _ _)(conj RM(account_snapshot_start s bs tx)) _ _ _ _ Run).
- intros u v E (A & B);exact(conj(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E A)
(account_snapshot_frame s u v bs tx E B)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (A & Snap) Fr.
split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(account_snapshot_trans s u v bs tx Snap
(heap_interval_accounts u v bs pl rows n bo arr tx log builder msg fence first owns A (fun _ _ W=>W) Dom Byte _)).
intros top addr Ptr _ End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr End).
- intros en last v At Fr Ad (A & Snap) Opt.
assert(Witness:forall x y rv,reached (function_body guestFn_get_account) s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\Qz30c9.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
refine(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first owns Rm (fun _ _ W=>W) Dom Be _).
intros top addr Ptr Low End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Key as[(Kp & Kb)|Resident].
2:{ refine(resident_optional bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>Qz30c9.account_snapshot s z bs tx) _ _ _ _ en last key v At A
(table_resident_key_frame s en tx 8 20 key Fr (proj1 Resident))
(table_resident_key_frame s en bs 72 20 key Fr (proj2 Resident)) (Ad key Ka) Opt Snap).
- intros x y _ E Old;exact(account_snapshot_frame s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(transaction_read_snapshot x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx (or_introl eq_refl) Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx (or_intror B) Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(account_snapshot_trans s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
split.
+ exact(returning_optional_account_tables _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block (Ad key Ka)
(fun x y rv W Q E=>proj1(Witness x y rv W Q E)) Opt).
+ exact(account_snapshot_trans s en last bs tx Snap
(optional_snapshot _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block (Ad key Ka)
(fun x y rv W Q E=>proj2(Witness x y rv W Q E)) Opt)).
Qed.

Theorem get_account_snapshot input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_key bs tx msg fence first s key ->has_word s(strlit "addr")key ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(get_account_snapshot_mode input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge (proj1 Ix) key _ Ka).
destruct(readable_key_reads bs tx msg fence first s key Key (proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(key_facts_of_lookup s bs tx key (proj2(proj2 Ix))Mode).
Qed.
End Qz30d7.

Module Qz30d8.
Import Qz30d7 Qz30cc Qz30c9 Qz30d6.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import Qzd65 Qz240c Qz2411 Qz240f Qz2412 Qz2413 Qz26ca Qz20f7 Qz182f Qz2417 Qz26ec Qz241b Qz2416 Qz2151 Qz1c55 Qz8b7 Qz3 Qz1 Qz1eed Qz44f Qz1a9 Qz8b1 Qz23 Qzd52 Qz12bc Qz24eb Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz11c8 Qzf19 Qz54 Qz30ba Qz308e Qz30ce Qz203d Qze3 Qz5 Qzf79 Qz1e Qz159.
Import Qz927 Qz8e9.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem checks_bundle sel ws kb main sys input ctxt s0 k (s t:S) sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz1e.entry_call start main sys ->reached main sys deploy_checks s ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s bs 72 20 key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[|exact(account_snapshot_frame s s t bs tx Eq(account_snapshot_start s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(table_resident_key_frame s x bs 72 20 key Ex Bk)as Bx.
pose proof(deploy_mark_indexes x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(lookup_indexes_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(Origin _ a (reached_trans _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & warm2 & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold heap_ptr_at in H,HH;rewrite H in HH;injection HH as <-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)
as(RT & item & address & items & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
destruct(cache_slot_below_block x ws bs item (proj1 Prefix) Placed)as(LowWs & Top).
assert(Mid:pinned_bundle cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(join_reservations x bs tx msg fence first O sel R RT)as Joined.
destruct(deploy_mark_layout x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity) ltac:(left;right;split;reflexivity))as(Y & _).
exact(runtime_subset y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(deploy_mark_band ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+ exact(deploy_mark_cache x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+ exact(deploy_mark_rows x y key r bs pl rows n bo arr tx log builder msg fence first first (n2w 0) address (pin_floor tx cacheTag) items Mx R Bx Kx Mark Before After Rows). }
destruct(root_window input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia) Ha Align ltac:(lia)
Front Now Below Read Floor (N.le_refl _) Spa)as(stop & Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(account_snapshot_trans s x y bs tx (account_snapshot_frame s s x bs tx Ex (account_snapshot_start s bs tx))
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first key r R (or_intror Bx) Mx Kx Mark))as Sy.
exact(account_snapshot_frame s b t bs tx Et(account_snapshot_trans s a b bs tx
(account_snapshot_frame s y a bs tx Ea Sy)
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid) H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(world_bundle cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold window_keys;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End Qz30d8.

Module Qz30d9.
Import Qz30c9 Qz30cc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze71 Qze6b Qz4f5 Qz26ba Qz8b7 Qz1ac0 Qze68 Qz3 Qz712 Qz2b5 Qz1 Qz1c2c Qzde Qz51 Qz50 Qz2c8 Qz1b44 Qzd52 Qz1c19 Qz1bec Qz477 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz1b27 Qz18 Qz48e Qze67 Qz2ac Qz498 Qz31e Qz479 Qz55 Qz300a Qz3012 Qz3014 Qz2f40 Qz308e Qz30b5 Qz30ce Qz491 Qz1483 Qz5 Qz1010 Qz1577 Qz159 Qz173 Qz8f Qz4f.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_stack_keys:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition creation_registered (x:S):=Live x /\Bundle x /\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma creation_registered_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
creation_registered x ->qbb o ev rec z ->creation_registered z.
Proof.
intros Fr Gap G D B Keep (L & Ix & Snap) Iz.
split;[exact(creation_live_local a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(account_snapshot_trans a x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
refine(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (conj G(conj D(conj B _))) Ix).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.

Lemma creation_registered_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->creation_registered x ->creation_registered z.
Proof.
intros Fr Gap E D B L.
exact(creation_registered_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1(proj1 L)))).
Qed.

Lemma creation_registered_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
creation_registered x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->creation_registered z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_registered_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_registered_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->creation_registered x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->creation_registered z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qz8f.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_registered_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
Lemma creation_registered_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h creation_registered site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_registered_local x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_registered_local x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_registered_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h creation_registered site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At (L & BundleX & Snap) Enter Run Flow.
split;[exact(creation_stack_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof BundleX as((hp & _ & _ & _ & Ptr & Al & Max & _) & _).
assert(Pt:heap_ptr_at z hp).
{ unfold heap_ptr_at;rewrite(Keys (strlit "heap_ptr") ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(account_snapshot_trans a x z bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia. }
refine(world_bundle cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al
(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & Found & _);rewrite(proj1 Mx)in Found.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))creation_stack_keys key I) f(effect_member f Check))
vs p ls rt Found (set_locals ls(dec_clock x)) z r (proj1 Mx) Run).
- intros q _ End;apply Low;change(w2n heap_limit)with scratchStart in Max;lia.
Qed.
Lemma creation_checked_registered (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_registered s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s creation_registered site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->creation_registered t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>creation_registered_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s creation_registered (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_registered_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_registered_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_registered f Ar T M site args Here). }
unfold create_direct in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_registered_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s creation_registered _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_registered_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_registered_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End Qz30d9.

Module Qz30da.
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
Import Qzd65 Qz22f3 Qz8d7 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz2ac Qz5d5 Qz81 Qz30cb Qz30d6 Qz30d4 Qz30c9 Qz203d Qze3 Qze97 Qz12ad Qz5 Qz1e Qz6a5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem read_optional_snapshot input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\ account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->
has_word s(strlit "addr")key ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
Qz30c9.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached (function_body guestFn_get_account_optional) s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\Qz30c9.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
refine(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first owns Rm (fun _ _ W=>W) Dom Be _).
intros top addr Ptr Low End _ _;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Mode as[(Phase & Block)|(Tx & Bl)].
- split.
+ exact(returning_optional_account_tables _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _) RM Phase Block Ka (fun x y rv W Q E=>proj1(Witness x y rv W Q E)) Run).
+ exact(optional_snapshot _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _) RM Phase Block Ka (fun x y rv W Q E=>proj2(Witness x y rv W Q E)) Run).
- refine(resident_optional bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>Qz30c9.account_snapshot s z bs tx) _ _ _ _ s t key ret (reached_root _ _) RM
Tx Bl Ka Run (account_snapshot_start s bs tx)).
+ intros x y _ E Old;exact(account_snapshot_frame s x y bs tx E Old).
+ intros x y addr Rx _ Mx _ Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(transaction_read_snapshot x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx (or_introl eq_refl) Mx Bind Write)).
+ intros x y addr rv Rx _ Mx B Bind Write Old.
exact(account_snapshot_trans s x y bs tx Old
(mark_block_snapshot x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx (or_intror B) Mx Bind Write)).
+ intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(account_snapshot_trans s x y bs tx Old Sxy)).
Qed.
End Qz30da.

Module Qz30db.
Import Qz30c9 Qz30d3 Qz30d7 Qz6a5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz2ef Qz21be Qz238f Qz2244 Qz252a Qz22eb Qz8b7 Qz3 Qz1c1f Qz1c2c Qz2eb9 Qze05 Qz44f Qz1a9 Qz2c2 Qzde Qzfc Qz8b1 Qz23 Qzd52 Qz12bc Qz477 Qz1f22 Qz18 Qzdf7 Qz185f Qz185e Qz2ac Qz2e7a Qz5d5 Qz31e Qz81 Qz11c8 Qz2f41 Qz30d9 Qz300a Qz30d0 Qz2f8d Qz30ba Qz1483 Qz203d Qze3 Qz5 Qz1010 Qz1e Qz173.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_registered sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed & Snap) Enter Body Fl.
split;[exact(creation_sender_live input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & _).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(declaration_domain guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr /\ account_block_key c bs addr \/
table_resident_key_at c tx 8 20 addr /\table_resident_key_at c bs 72 20 addr).
{ destruct(readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(key_facts_of_lookup c bs tx addr (proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items addr rv ws item kb
Decl M0 Site Rp U P (conj Place Rows) Before After Floor Work Mode Addr Body Lz)as(Post & Next).
split.
2:{ exact(account_snapshot_trans a x z bs tx Snap(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor (proj1 Ic) addr Mode Addr))). }
split.
+ exact(proj1(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Lemma creation_registered_prefix sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_registered sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End Qz30db.

Module Qz30dc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22eb Qz2e9 Qz10ff Qzd7f Qz1ac0 Qz1c1f Qz1c2c Qz44f Qz1a9 Qzde Qzfc Qzd52 Qz473 Qz1b26 Qz477 Qze0 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz2f41 Qz30d9 Qz30db Qz2f40 Qz1483 Qz5 Qz1e Qz1b4c.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live:=(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).

Lemma creation_registered_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma creation_registered_first_cut sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest1 m /\P m /\evaluate(gc_rest1,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r
(fun _=>false) M Fr Gap C1 _ (proj1(proj2 creation_pointer_checks)) _ (reached_root _ _) Run Flow).
- intros y v;exact(creation_registered_prefix cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma creation_registered_to_nonce sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site f args,create_reads f=true ->calls_here site f args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_registered_first_cut sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v create_reads
K (path_mapped _ _ _ _ M Visit) Fr Gap Im (Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r
create_inc M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here)) Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End Qz30dc.

Module Qz30dd.
Import Qz30c9 Qz30d3 Qz30d7 Qz6a5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import Qzd65 Qz2ef Qz23f9 Qz229a Qz20f7 Qz182f Qz2680 Qz1f17 Qz2151 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz2e6d Qz2e6c Qz2e6e Qz16fc Qzde Qzfc Qzd52 Qz12bc Qz24eb Qz1f22 Qz18 Qzdf2 Qz1c4d Qz3d2 Qz11fd Qz31e Qz54 Qz22ed Qz30d9 Qz3011 Qz3010 Qz30ba Qz308e Qz1483 Qz11fb Qz5 Qz670 Qzc08 Qz1010 Qz6a5 Qz159 Qzebc.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_bundle sel ws kb (s t:S) ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)
as(_ & item & address & inner & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
2:{ refine(account_snapshot_frame s fin t bs tx Exit(account_snapshot_trans s en fin bs tx
(account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(nonblock_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (table_address r) rv Rm (or_introl eq_refl) SlotE Me Tab
(or_introl(ex_intro _ ca(ex_intro _ (n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(owning_state_frame t fin _ _ _ _ _ sel (eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ destruct(cache_slot_below_block en ws bs item (proj1 Prefix) Placed)as(Low & Top).
destruct(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto)
Me Rm (or_introl SlotE) Re H Query Tab Key V SetCall)as(_ & Keep & _).
apply(cache_placed_slab en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep (n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qz670.contained_word;change(w2n(n2w 88:word 64))with 88;lia.
+ exact(cache_resident_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp ca(n2w 1)rv
Prefix (or_introl eq_refl) SlotE Re H Al Lim Query Me Tab Key V SetCall).
+ exact(warm_query_rows en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) inner r hp ca(n2w 1)rv
Me After Rows (or_introl SlotE) Re H (or_intror Query) Tab Key V SetCall).
Qed.

Lemma creation_warm_registered sel ws kb (a e o s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route (L & Seed & Snap) Enter Body Fl.
split;[exact(creation_warm_live a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=Qz23f9.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(creation_warm_bundle sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin & Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After (eq_sym Exit) Pin)
(account_snapshot_frame a t z bs tx (eq_sym Exit)(account_snapshot_trans a s t bs tx Snap Step))).
Qed.
End TrackCache.
End Qz30dd.

Module Qz30de.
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
Import Qz1ef9 Qz1f0c Qz2212 Qz1cfe Qz20f7 Qz218c Qz1f0e Qz1c32 Qz8b7 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3c8 Qz3e4 Qz184e Qz1a9 Qz2c2 Qzde Qz8b1 Qzd52 Qz473 Qz18 Qz2c Qz2ac Qz10 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz1576 Qz165f Qz5 Qzc08 Qz1c5c Qz1c5d Qz1010 Qzc Qz159.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (ws:word 64)(item:table_instance)(L:list table_instance).
Definition destruction_state (x:state 64 F):=
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=destruction_state.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruction_move (x y:state 64 F):operand_heap x y ->Step x ->Step y.
Proof.
intros (G & D & B & W) (Rows & Place & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- split.
2:refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
refine(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.

Lemma destruction_same (x y:state 64 F):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq;apply destruction_move;apply(operand_heap_frame x x y Eq);repeat split;intros;reflexivity.
Qed.






End Layout.
End Qz30de.

Module Qz30df.
Import Qz30da Qz30c9 Qz30cb Qzd65.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2ef Qz4f5 Qz23f9 Qz229a Qz182f Qz2402 Qz8b7 Qz3 Qz1 Qz1c1f Qz1c2c Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qze05 Qz16fc Qz44f Qz1a9 Qzde Qzfc Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz1f22 Qz18 Qz186f Qz2ac Qz5d5 Qz11fd Qz31e Qz81 Qz11c8 Qz54 Qz3017 Qz300f Qz30d9 Qz30dc Qz30dd Qz30de Qz30cf Qz30ba Qz1483 Qz11fb Qze3 Qz5 Qz1cf9 Qz1010 Qz1e.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem created_alive_rows_placed input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(created_key_reads x bs tx msg fence first target
(created_key_keep en x _ _ _ _ _ _ (preserve_reservations_frame en x _ _ _ _ _ eq_refl) Mode)(proj2(proj2 I)))as(Kp & Kb).
destruct(read_optional_snapshot input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge (proj1 I) target (or_intror(conj Kp Kb)) eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(resident_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_intror(conj Kp Kb)) eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ refine(account_snapshot_trans en x _ bs tx
(account_snapshot_frame en en x bs tx eq_refl(account_snapshot_start en bs tx)) _).
refine(account_snapshot_trans x y _ bs tx Sxy _).
lazymatch goal with |- account_snapshot y ?st bs tx=>refine(account_snapshot_frame y last st bs tx eq_refl _) end.
refine(interval_accounts y _ bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Ry (fun _ _ W=>W) Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(destruction_move bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Lemma creation_alive_registered sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
split;[exact(creation_alive_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz23f9.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(creation_alive_packet (fun _ _=>True) input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx (conj Rows Place) Body)as((Next & Post) & Step).
split;[|exact(account_snapshot_trans a w z bs tx Snap
(account_snapshot_trans w en z bs tx (account_snapshot_frame w w en bs tx eq_refl(account_snapshot_start w bs tx)) Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma registered_to_deploy_sites sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached gc_body h gc_rest1 m ->
creation_named_reads m ev bs tx msg fence first ca ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site args,calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(creation_registered_to_nonce cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(creation_warm_registered cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_registered sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End Qz30df.

Module Qz30e0.
Import Qz30d7 Qz30cc Qz30c9 Qz30d6.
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
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2ef Qz23fa Qz2299 Qz23f9 Qz229a Qz240c Qz182f Qz8b7 Qz3 Qz1 Qz1c1f Qz2e7c Qz2e84 Qz2e6f Qz2ebb Qz2e6d Qz2e6e Qz16fc Qz44f Qzd7b Qz1a9 Qzde Qz1c5a Qzfc Qz8b1 Qz23 Qzd52 Qz12bc Qz473 Qz24eb Qz1f22 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz3d2 Qz11fd Qze1 Qz31e Qz81 Qz11c8 Qz54 Qz30d8 Qz3018 Qz301b Qz30d9 Qz30df Qz30d0 Qz2f8d Qz30ba Qz308e Qz6f5 Qz1483 Qzbfc Qz203d Qz11fb Qze3 Qz5 Qz1cf9 Qz1010 Qz1e.
Import Qz927 Qz8e9 Qz1eed.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz30c9.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(root_getter_rows_placed input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items target value ws item kb
D Origin Map Sys (reached_trans _ _ _ _ _ _ Sub ReadSite) U P (conj Place Rows) Before After Sponge Work (or_intror(conj Tx Bl)) eq_refl Get ltac:(lia))as(Placed & Next).
pose proof(receipt_getter_packet sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
assert(Px:pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(checks_bundle cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys (reached_trans _ _ _ _ _ _ Sub Post) Work Before After U P Tail ltac:(lia) Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx Px)as(Last & Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(get_account_snapshot_mode input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge (proj1 Ie) target (or_intror(conj Tx Bl)) eq_refl)as Read.
exact(account_snapshot_frame en last z bs tx Frame(account_snapshot_trans en x last bs tx
(account_snapshot_frame en mid x bs tx eq_refl(account_snapshot_trans en e mid bs tx
(account_snapshot_frame en en e bs tx eq_refl(account_snapshot_start en bs tx)) Read)) Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Theorem deploy_bundle sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.

Lemma creation_deploy_registered sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
split;[exact(creation_deploy_live input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz23f9.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt s0 k a p u D Site) Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(account_snapshot_trans a x z bs tx Snap
(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx)) Step))).
Qed.

Lemma registered_to_nonce_sites sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->linked_slot h msg 152 ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall x,reached gc_body h gc_col x ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation gc_col x
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(gc_body,h)=(r,t) ->finish_or_error r ->
let P:=creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached gc_body h gc_rest2 m /\P m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(registered_to_deploy_sites cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_registered sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low (path_mapped _ _ _ _ M At) Fr Gap Seed Here).
Qed.
End TrackCache.
End Qz30e0.

Module Qz30e1.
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
Import ListNotations.
Import Qz229a Qz2629 Qz265b Qz261c Qz26d1 Qz20f7 Qz2449 Qz26b2 Qz2151 Qz8b7 Qz3 Qz1 Qz24f8 Qz24f7 Qz1a9 Qz23 Qzd52 Qz18 Qz2ac Qz81 Qz308e Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_mark_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run (R & item & address & L & (Placed & Cache) & Gap & J & High & Rows & Sep).
destruct(resident_mark_created s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_ & Move & _).
split;[exact(Move sel R)|].
destruct(mark_created_layout s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(pin_floor tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next & Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(cache_slot_below_block s ws bs item(proj1 Cache)Placed))as Base.
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(resident_mark_early s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia) Top).
Qed.



End TrackCache.
End Qz30e1.

Module Qz30e2.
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
Import Qz229a Qz22eb Qz8b7 Qz3 Qz1 Qz44f Qz6ad Qzd52 Qz12bc Qz927 Qz1ba Qz18 Qzdf7 Qz8e9 Qz5d5 Qz81 Qz11c8 Qz30d2 Qz30e0 Qz30e1 Qz30b8 Qz308e Qz30ce Qz5 Qz12ab Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma ordinary_world_bundle (x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed
(fun stamp=>world_bundle stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.

Lemma ordinary_creation_mark_bundle (s t:S) bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
evaluate(function_body guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>creation_mark_bundle stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.

Lemma ordinary_attempt_nonce_bundle sel ws kb input ctxt initial k d (s t:S) ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz1e.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d (function_body guestFn_increment_nonce) s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>attempt_nonce_bundle stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.

Lemma ordinary_deploy_bundle sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
store_bundle en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
store_bundle z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed
(fun stamp=>deploy_bundle stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End Qz30e2.

Module Qz30e3.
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
Import Qz1f4f Qz3 Qz3d1 Qzd52 Qz1ba Qz18 Qz2e5 Qz139b Qzd78 Qz54 Qz30ba Qz30cd Qz2488 Qz3068 Qz308e Qz30ce Qz1dc0 Qz60b Qz5 Qzddd.
Import Qz30e2.
Import Qz30b8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

(* The initial packet has no heap-backed segments. Instantiating its
   lower bound with the candidate segment itself rules out both forms. *)
Lemma root_bundle_head (head:T) bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_structure(initial_frames head) ->beacon_packet_fields head ->
store_bundle head bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall ev rec tail,current_chain (initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(store_bundle_exit (initial_frames head) bs pl rows n bo arr tx log buf msg fence first ((ev,rec)::tail) ws kb X (store_bundle_frame head (initial_frames head) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B) _).
intros p r I b len Alloc.
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.

Lemma snapshot_bundle (post launch en:T) hp bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
table_heap_frame post launch hp hp ->snapshot_cells post launch ->
state_frame en=state_frame launch ->
store_bundle post bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame (Gl & _) In Old.
apply(store_bundle_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(bundle_heap_frame tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp
Before After Frame (fun k _=>f_equal (fun g=>FLOOKUP g k) Gl) Seed).
Qed.
End Qz30e3.

Module Qz30e4.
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
Import ListNotations.

Import Qzd65 Qz1f3e Qz1c09 Qz1c13 Qz1f38 Qz21ab Qz8b7 Qz1684 Qz1735 Qzd52 Qz1da Qz2e5 Qz5d5 Qz1683 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz2fba Qz22f1 Qz247c Qz303c Qz306b Qz3068 Qz30b4 Qze97 Qz1700 Qz670 Qzc08 Qz1e Qz159 Qzc0d.
Import Qz30e3 Qz308e.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* An empty registry and a cache still below the block record need no
   per-frame exclusion checks, even for nested frames. *)
Theorem storage_head_empty {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
launch_rollback_seed s tx log address ->
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
w2n bs+80<=w2n log ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(cache_regions_fit s bs ws item Low W)as Fit.
pose proof(Fit ws 40 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Bound).
destruct(seed_rollback_live_w s bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first Active ltac:(lia) (N.le_refl _) Seed)
as(hp & os & fs & ws0 & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
assert(Rt:runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exists hp,os,fs,ws0;exact Layout).
pose proof(receipt_cache_initial s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,live_cache s u r ->forall c k,instance_segments r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H & Al & Max & BT & TF & FM & MF & FH & _).
assert(Live:live_cache s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item W ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k (or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_ & _ & _ & BT & TF & FM & _).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+ exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+ split;[apply pointer_floor_nil|intros h r H R (src & [] & _)].
Qed.

(* Ordinary roots may inherit a relocated cache, and some callers have
   already modified the journal. Keep their entry evidence separate. *)
Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
let s:=initial_frames head in
(exists address ws item,
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
launch_rollback_seed s tx log address /\
witness_storage_cache s bs ws item /\sourceBase<=w2n ws /\cache_placed s ws bs) \/
(exists (old:state 64 F) ws item kb hp oldTx oldMsg address,
live_cache old ws item /\heap_ptr_at old hp /\w2n hp<=w2n tx /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed s ws bs /\cache_record_gaps bs oldTx oldMsg item /\
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) /\
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)) \/
(exists ws kb X,store_bundle head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/
storage_chains bs pl rows n bo arr tx log buf msg fence first s.
End Qz30e4.

Module Qz30e5.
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
Import Qz1ab1 Qz2171 Qz2172 Qz1ef9 Qz1682 Qz20d6 Qz2151 Qz8b7 Qzd4 Qz17c Qz1386 Qz1a9 Qzde Qz1aac Qzd52 Qz1321 Qz18 Qz2ac Qze93 Qz81 Qz3068 Qz30b6 Qz1981 Qz1377 Qzf0d Qz5 Qz670 Qz1e Qz159.
Import Qz1f4a.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem blockhash_storage_step input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).

assert(Keep:forall h os fs hot,runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h os fs hot ->
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(heap_fold s hp h H(proj1 R))as Eq;subst h.
exact(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp os fs hot
R Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W). }
refine(storage_rows_step s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(cache_slot_below_block s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(heap_fold s hp h H H0)as Eq;subst h.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply W.
-- unfold contained_word,outside_ancestor in *;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(cache_regions_fit s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner hp old fresh warm
Before After G J Dom Byte W Lay (Keep hp old fresh warm Lay) Rows).
Qed.
End Qz30e5.

Module Qz30e6.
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
Import Qz1b6f Qz1c09 Qz20d6 Qz21ab Qz8b7 Qzd4 Qz1c07 Qz1850 Qz156b Qz16fd Qz1386 Qz1684 Qz1466 Qzd52 Qz1ba Qz1390 Qzed2 Qz3068 Qz1981 Qz1377 Qz165b Qze99 Qze97 Qzf0d Qzc08 Qz159 Qz4f.
Import Qz1f4a.
Open Scope N_scope.

(* The same prior and inner row witnesses survive writes below the block.
   Reconstructing an existential history here would lose the registry gap. *)
Theorem interval_registry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
rollback_live_p t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
forall h r,heap_ptr_at t h ->reusable_instance_ready t h r ->registered_storage_table prior(table_address r) ->
reusable_instance_ready s hp r.
Proof.
intros (rn & L & N & Cap & Dir & Targets & (h & old & fresh & warm & Lay) & Hist & Ext & Cover)
Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(heap_fold s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:rollback_live_w s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm)
by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:rollback_live_w t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L stop old fresh warm).
{ apply(rollback_w_keep s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm stop
Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R (Low & End).
destruct(witness_regions_bounds s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first rn prior L hp old fresh warm W b len R)as(_ & _ & Bound).
apply Keep;[|lia].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & S)]]]];try lia.
pose proof(extended_row_above_block s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt & Ct & Dt & Tt & Lt & Ht & Et & Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q & I & Eq).
destruct(inner_extended_sep t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L q Et I stop old fresh warm Lt)as(Q & _).
assert(q=r)by exact(reusable_address_unique t stop h q r Q R Eq);subst q.
exact(proj1(inner_extended_sep s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L r Ext I hp old fresh warm Lay)).
Qed.

Theorem storage_interval_step {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
heap_ptr_at s hp ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
base<=w2n bs ->(forall ws item,live_cache s ws item ->base<=w2n ws) ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(reserved_chain t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,packet_allocations t p b len ->
(reserved_chain s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\packet_allocations s u b len) \/
w2n hp<=w2n b) ->
(exists ws item,live_cache s ws item /\live_cache t ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
Proof.
intros ((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h & H & Al & Max & BaseWs & W).
pose proof(heap_fold s hp h Ptr H)as Same;subst h.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns).
{ intros owns Own.
apply(arith_runtime s t bs tx msg fence first owns _ base Own Tables
(or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)) Front Kh Bs Ts Dom Byte).
intros q P;pose proof(heap_fold s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(cache_regions_fit s hp ws item BaseWs W)as Fit.
assert(Live:live_cache t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(cache_regions_frame s t hp hp ws item W (N.le_refl _) Ws Dom Byte).
intros b len a Seg (Begin & End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_ & _ & _ & Span & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l & u & Min & P).
pose proof P as(tab & b & k & v & c & S & Bound & _).
pose proof W as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(cache_bounded_frame s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit (table_address item) 88 (or_intror (or_introl (conj eq_refl eq_refl))))as(_ & _ & End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k (or_intror Seg));lia. }
destruct(interval_registry s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp
R Ptr Top Al (conj(N.le_refl _)Max) Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt & Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k (or_introl Old) Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End Qz30e6.

Module Qz30e7.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2176 Qz1ef9 Qz1c09 Qz1682 Qz2178 Qz21ab Qz20c4 Qz2090 Qzd4 Qz17c Qz450 Qz1899 Qz188a Qz1386 Qz1a9 Qzde Qz127b Qz152c Qz2065 Qz18 Qz2c Qz81 Qz22f0 Qz3068 Qz5 Qzd2a Qzdde Qz1e Qz159 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem workspace_frame input ctxt s0 k (s t:state 64 HostMemory.HostMemory) (op:word 8) ev rec hp
bs pl rows n bo arr tx log buf msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
(read_arithmetic op \/read_memory_code s (w2n op)) ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->(read_memory_code s (w2n op) ->placed_frame_buffer s ev) ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,s)=(None,t) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall key,List.In key table_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\
(forall key,List.In key Qz1682.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
exists base,base<=w2n bs /\(forall ws item,live_cache s ws item ->base<=w2n ws) /\
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call ((ws & item & _ & (lo & hi & _ & tab & b & i & v & c & Gas & Bound & _) & Cache & _) & _).
pose proof Cache as(_ & _ & _ & _ & _ & Name & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & kb & _ & _ & Key & _).
destruct(dispatch_witness_workspace input ctxt s0 k s ws kb D Site Name Key)as((Front & _ & (digits & Origin & Room) & _) & _).
assert(Each:forall w q,live_cache s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(executing_stack_floor s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:digit_workspace_before start ws).
{ intros d H;pose proof(heap_fold _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(arithmetic_interval input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_ & Keys & _ & J & W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _ (w2n ws)(conj Small(conj Each _))))).
change(w2n heap_limit)with scratchStart in Lim;intros;apply W;lia.
- pose proof(keccak_ready_at_dispatch start s Ms (declaration_base guestAst _ s0 D) Site)as Rdy.
destruct(memory_read_interval input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X (Buffer Mem) Fetch Fr Floor Gap Ptr Lim Call)as(_ & Keys & W).
pose proof(dispatch_counter_frame s t _ M Fetch (memory_route_counter s _ Mem) Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _ (w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End Qz30e7.

Module Qz30e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b1e Qz1f3e Qz20c4 Qz2090 Qz8b7 Qz450 Qz1893 Qz188f Qz1899 Qz189f Qz44f Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz1376 Qz8c Qz3d1 Qz8b1 Qz127b Qz23 Qz189a Qzd52 Qz1ba Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz10 Qz15af Qz1b42 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz2fba Qz30bd Qz30e5 Qz24ba Qz248b Qz303c Qz24bc Qz2489 Qz248c Qz306b Qz30e4 Qz3068 Qz30e6 Qz30e7 Qz1981 Qz1377 Qze3 Qzf0d Qz5 Qz1e Qzc Qz3b9 Qz1375 Qz63.
Import Qz234d.
Import Qz306a Qz1f4a.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem protected_memory input ctxt s0 k (x a u y:S) bs pl rows n bo arr tx log buf msg fence first (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call a ->
state_frame a=state_frame x ->state_frame y=state_frame u ->clock y<=clock x ->
((read_arithmetic op \/read_memory_code a (w2n op)) \/w2n op=64 \/w2n op=92) ->w2n sponge_frontier<=w2n bs ->
guest_arenas a ->(forall ev,active_child a ev ->read_memory_code a (w2n op) ->placed_frame_buffer a ev) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
(exists ws item,live_cache x ws item /\live_cache y ws item) /\
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After (Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:current_chain x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:current_chain a ev rec tail).
{ pose proof(f_equal (@globals 64 _) Entry:globals a=globals x)as G.
unfold current_chain;rewrite G;exact(conj E(conj Cur(spill_chain_memory x a ev rec _ (f_equal(@memory 64 _)Entry) Spill))). }
pose proof(xinv_data x a root stack ev rec tail l Nest (f_equal(@memory_globals _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(packet_owner_reserved start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(reserved_chain_mg x a bs tx msg fence first _ (f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry) R)as Ra.
destruct(packet_owner_frame x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(receipt_order_frame x a Entry Order)as Ord.
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev (proj1 Ca)).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x a _ Entry (Store ev rec tail Cx))as Sa.
assert(Class:(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)))by tauto.
pose proof(packet_stack_frame x a msg Entry Old)as Floor.
pose proof(fun Q=>packet_arithmetic_keeps input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q
D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _ (conj(chain_regions_seed a ev rec tail Ca) Ord))as(Keep & Xu & Obs & Backward & _).
pose proof(chain_regions_exit a u ev rec tail root stack Ca Nest (proj1(proj1 Xu)) Obs)as Cu.
assert(Back:reserved_chain u bs tx msg fence first ((ev,rec)::tail) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,packet_allocations u p b len ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\
exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\packet_allocations a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,live_cache a ws item /\live_cache u ws item) /\
storage_head bs pl rows n bo arr tx log buf msg fence first u ((ev,rec)::tail) /\
(forall region,runtime_tables_owning a bs tx msg fence first region ->runtime_tables_owning u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(blockhash_storage_step input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe (executing_stack_floor a ev rec Sx) Gap (proj1 Sx) Call Before After Sa Back). }
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(tload_storage_step input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe (executing_stack_floor a ev rec Sx) Gap (proj1 Sx) Call Before After Sa Back). }
destruct(workspace_frame input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)
as(Keys & Ws & J & base & Low & Work & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(storage_interval_step a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto))
Dom Byte Low Work Words Ws
(J journal_key ltac:(cbn;tauto)) (J (strlit "journal") ltac:(cbn;tauto)) (J (strlit "journal_cap") ltac:(cbn;tauto))
Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws & item & LiveA & LiveU) & Both).
split.
{ exists ws,item;change(live_cache(state_frame x)ws item /\live_cache(state_frame y)ws item).
rewrite <-Entry,End;exact(conj LiveA LiveU). }
exact(stationary_chains start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs (proj1 Both)).
Qed.

Lemma protected_same start (x y:S) bs pl rows n bo arr tx log buf msg fence first:
state_frame y=state_frame x ->clock y<=clock x ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time (Full & Old & Owned & Order & Store).
intros e r rest (A & B & Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x y _ Same
(Store e r rest (conj A(conj B(spill_chain_memory y x e r _ (eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.

Definition placed_workspace (a:S)(op:word 8):=
read_arithmetic op \/w2n op=64 \/w2n op=92 \/
(read_memory_code a (w2n op) /\forall ev,active_child a ev ->placed_frame_buffer a ev).

Lemma workspace_cases a op:placed_workspace a op ->
((read_arithmetic op \/read_memory_code a (w2n op)) \/w2n op=64 \/w2n op=92) /\
(forall ev,active_child a ev ->read_memory_code a (w2n op) ->placed_frame_buffer a ev).
Proof.
unfold placed_workspace;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_ & Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq & _)|[Eq|[([|] & Eq)|(Eq & _)]]]];cbn in Eq;lia.
Qed.

Section Prefix.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_remaining (Live:S->Prop):=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->~placed_workspace a op ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem memory_transitions input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first (Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_remaining start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(state_frame y=state_frame x))as[Same|Diff].
{ pose proof(protected_same start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia) Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(placed_workspace a op))as[Placed|R].
- destruct(workspace_cases a op Placed)as(Kind & Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(consumer_arenas start x frame_loop lower M (declaration_base _ _ _ D) U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(protected_memory input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia) Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End Qz30e8.

Module Qz30e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3e Qz20c4 Qz208f Qz8b7 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz31b Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz1afa Qz81 Qz54 Qz2fba Qz2f9d Qz234d Qz303c Qz24bc Qz306b Qz30e4 Qz30e8 Qz1dc1 Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=protected_driver start bs pl rows n bo arr tx log buf msg fence first.
Definition storage_writer_steps (Live:state 64 F->Prop):=
forall x y j,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->state_frame y<>state_frame x ->
(cleanup_step(dec_clock x)y j ->storage_chains bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz1e.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
~priced_stack_at a op ->reached driver head frame_dispatch_call a ->List.In(w2n op)packet_writers ->storage_chains bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

(* Only memory handlers need the placement, and only the range-sensitive
   ones use metering. The earlier states of this very run supply the meter. *)
Definition storage_buffers (head:S) lower (Live:S->Prop):=
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->Live x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->read_memory_code a (w2n op) ->
forall ev,active_child a ev ->placed_frame_buffer a ev.

Theorem remaining_from_writers (start head:S) cut bs pl rows n bo arr tx log buf msg fence first Live:
mapped start ->payment_meter_origin head cut Live ->
storage_buffers head (cut+1+1) Live ->
storage_writer_steps start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
storage_remaining start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qz2e5.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head frame_dispatch_call a)
by exact(reached_iteration_dispatch _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(packet_remaining_byte a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold placed_workspace.
+ now left.
+ right;now left.
+ right;right;now left.
+ right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia) Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(payment_dispatch_ranges start a x (proj1 M) Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch (or_introl Range))).
Qed.




(* A pre-state has strictly more clock than its successor.  This makes
   earlier packet and access sites available even for a continuing step
   which uses those sites to establish its own buffer placement. *)
End Qz30e9.

Module Qz30ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz1e6f Qz44f Qz1a9 Qz1b4 Qz8b1 Qz127b Qz15aa Qzd52 Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz2fba Qz305f Qz2f9d Qz234e Qz3061 Qz234c Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3060.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



End Driver.
End Qz30ea.

Module Qz30eb.
Import Qz30b1 Qz308b Qz30b3 Qz30a9.
Import Qz466.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3e Qz1959 Qz1f4f Qz8b7 Qz1893 Qz1898 Qz188f Qz1899 Qz189f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz23 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz1b65 Qz1b67 Qz5d5 Qz10 Qz15af Qz1afe Qz1b42 Qz1ff6 Qz1fe6 Qz1ecd Qz18b3 Qz308c Qz1afa Qz81 Qz54 Qz55 Qz2fba Qz248b Qz303c Qz24bc Qz2489 Qz248c Qz2488 Qz3068 Qz306a Qz60b Qze3 Qz5 Qz1fc7 Qz1e Qzc Qz3b9.
Import Qz234d.
Import Qz3060.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz306b Qz30ae.
Local Opaque evaluate guest_table guestAst.
Theorem protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
cut+1<=clock head ->
(root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head) ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head) ((ev,rec)::tail)) ->
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(timed_driver_packet_fields_timed_exited input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(completed_authorizations_up start cut (cut+1) ltac:(lia) Auth))as Rows.
pose proof(payment_root_at_timed_exited input ctxt s0 k (cut+1) D (setter_tables_next _ _ Ready) Rows Transfers U P head ltac:(lia) At)as Root.
pose proof(return_prepared_authorization_fields input ctxt s0 k cut D U P (proj2 Auth))as Fields.
pose proof(payment_root_placement_timed_exited input ctxt s0 k cut D U P
(return_guarded_depth_operands input ctxt s0 k cut D U P Ready
(return_preparation_field_authorizations input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields))
(setter_tables_next _ _ Ready) Rows Transfers head At Low)as RootPlace.
exact(placed_storage_initial input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At U P ltac:(lia) Root RootPlace Seed Head).
Qed.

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
Import ListNotations.
Import Qzd65 Qz1f3e Qz1c09 Qz1c13 Qz1f38 Qz21ab Qz8b7 Qz1684 Qz1735 Qzd52 Qz1da Qz2e5 Qz5d5 Qz1683 Qz1fe6 Qz1ecd Qz18b3 Qz308c Qz81 Qz2fba Qz22f1 Qz247c Qz303c Qz306b Qz3068 Qz30b4 Qze97 Qz1700 Qz670 Qzc08 Qz1e Qz159 Qzc0d.
Import Qz30e3 Qz308e.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qz30e4 Qz30ae.
Local Opaque evaluate guestAst.
Theorem storage_sites_from_entry_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_packets start head (cut+1) bs tx msg fence first Live ->
storage_transitions start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(protected_sites input ctxt s0 k head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(protected_initial_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address & ws & item & Active & Seed & W & Low & Place)|[
(old & ws & item & kb & hp & oldTx & oldMsg & address & Cache & H & Early & Prefix & Place & Gaps & Journal & State)|[(ws & kb & X & Bundle)|Chains]]].
- exact(storage_head_empty (initial_frames head) bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(storage_head_inherited old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address
Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia) State ev rec tail Chain).
- exact(root_bundle_head head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b1e Qz1f3e Qz20c4 Qz2090 Qz8b7 Qz450 Qz1893 Qz188f Qz1899 Qz189f Qz44f Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz1376 Qz8c Qz3d1 Qz8b1 Qz127b Qz23 Qz189a Qzd52 Qz1ba Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz10 Qz15af Qz1b42 Qz1fe6 Qz1ecd Qz18b3 Qz308c Qz81 Qz54 Qz55 Qz2fba Qz30bd Qz30e5 Qz24ba Qz248b Qz303c Qz24bc Qz2489 Qz248c Qz306b Qz30e4 Qz3068 Qz30e6 Qz30e7 Qz1981 Qz1377 Qze3 Qzf0d Qz5 Qz1e Qzc Qz3b9 Qz1375 Qz63.
Import Qz234d.
Import Qz306a Qz1f4a.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import Qz30e8 Qz30ae.
Local Opaque evaluate guest_table guestAst.
Theorem storage_sites_remaining_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_packets start head (cut+1) bs tx msg fence first Live ->
storage_remaining start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(storage_sites_from_entry_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Before After Initial Packets
(memory_transitions input ctxt s0 k head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live
D At U P Front Before After Steps)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3e Qz20c4 Qz208f Qz8b7 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz31b Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz308c Qz1afa Qz81 Qz54 Qz2fba Qz2f9d Qz234d Qz303c Qz24bc Qz306b Qz30e4 Qz30e8 Qz1dc1 Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.

Import Qz30e9 Qz30ae.
Local Opaque evaluate guest_table guestAst.
Theorem storage_sites_writers_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_meter_origin head cut Live ->payment_packets start head (cut+1) bs tx msg fence first Live ->storage_buffers head (cut+1+1) Live ->
storage_writer_steps start head (cut+1) bs pl rows n bo arr tx log buf msg fence first Live ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(storage_sites_remaining_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Front Before After Initial Packets
(remaining_from_writers start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem storage_sites_guarded_timed_exited input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start(cut+1) ->saved_pair_words Qz1e.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->completed_authorizations start cut ->
timed_transfer_sites start (cut+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
payment_meter_origin head cut Live ->
(forall high,cut<=high ->
(receipt_packet_cases start head (high+1+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (high+1+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live) ->
payment_packets start head (high+1) bs tx msg fence first Live /\
storage_buffers head (high+1+1) Live /\
storage_writer_steps start head (high+1) bs pl rows n bo arr tx log buf msg fence first Live) ->
receipt_packet_cases start head (cut+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (cut+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall (budget:nat) high,cut<=high ->clock head<high+1+N.of_nat budget ->
unpaired_releases_from Qz1e.entry_call start(high+1) ->
saved_pair_words Qz1e.entry_call start(high+1) ->
receipt_packet_cases start head (high+1) bs tx msg fence first Live pl rows n bo arr log buf /\
receipt_access_sites start head (high+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Live)
by exact(All (N.to_nat(clock head)) cut ltac:(lia) ltac:(lia) U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+ intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+ intros x Past On Time.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past));lia.
- destruct(raised_transaction_cut _ _ _ Uh Ph)as(Up & Sp).
destruct(Rule high H (IH (high+1) ltac:(lia) ltac:(lia) Up Sp))as(Packets & Buff & Steps).
refine(storage_sites_writers_timed_exited input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live
D At Uh Ph (setter_tables_up _ (cut+1) (high+1) ltac:(lia) Ready) _ (timed_transfer_sites_up _ (cut+1)(high+1) ltac:(lia) Prologue) Front Before After _ _ Packets Buff Steps).
+ exact(completed_authorizations_up start cut high H Auth).
+ intro Time;exact(Initial ltac:(lia)).
+ intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz1e6f Qz44f Qz1a9 Qz1b4 Qz8b1 Qz127b Qz15aa Qzd52 Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz308c Qz81 Qz54 Qz55 Qz2fba Qz305f Qz2f9d Qz234e Qz3061 Qz234c Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3060.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz30ea Qz30ae.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.
Lemma payment_protected_sites_timed_exited (start s:state 64 HostMemory.HostMemory) lower:
(forall high,lower<=high ->payment_startup start (high+1)) ->code start=guest_table ->reached Qz1e.entry_call start driver s ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
runtime_tables_owning s bs tx msg fence first owns ->receipt_root_query s msg owns ->
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) ->
(forall child,active_child s child ->child_message_links s child msg) ->
(forall ev,active_child s ev ->cell_nat s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->balance_target_owned owns s ->
payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
payment_meter_origin s lower L ->
receipt_creation_bindings start s (lower+1) bs tx msg fence first (payment_history L s) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->read_case(w2n op) ->~(w2n op=71 /\balance_target_owned owns a) ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)) ->
memory_globals a<>memory_globals s ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a (lower+1) ->L a ->
(List.In(w2n op)packet_writers ->payment_framed_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall input ctxt s0 k, evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->completed_authorizations start lower ->
timed_transfer_sites start (lower+1) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
(forall high,lower<=high ->
(receipt_packet_cases start s (high+1+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (high+1+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L) ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first L x) ->
packet_writer_regions s (lower+1) bs tx msg fence first L ->
storage_writer_steps start s (high+1) bs pl rows n bo arr tx log buf msg fence first L) ->
receipt_packet_cases start s (lower+1) bs tx msg fence first L pl rows n bo arr log buf /\
receipt_access_sites start s (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(storage_sites_guarded_timed_exited input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L
D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->enters_loop frame_guard x=true ->high+1+1<=clock x ->
payment_active_head (set_clock k s0) s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(payment_iteration_heads bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(set_clock k s0) s (high+1) (Seed high H) Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ (conj _ (conj Pair _)) _).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time (pre & Past & On & Cut & Same & Hist) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre (conj Past(conj On(conj Earlier(conj Same Hist))))) Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads (payment_pass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns (set_clock k s0) s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,Active.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in Active;injection Active as <-;exact Buf.
Qed.
End Driver.
End Qz30eb.

Module Qz30ec.
Import Qz466.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3e Qz1959 Qz1f4f Qz8b7 Qz1893 Qz1898 Qz188f Qz1899 Qz189f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz23 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2ac Qz1b65 Qz1b67 Qz5d5 Qz10 Qz15af Qz1afe Qz1b42 Qz1ff6 Qz1fe6 Qz1ecd Qz18b3 Qz1afa Qz81 Qz54 Qz55 Qz2fba Qz248b Qz303c Qz24bc Qz2489 Qz248c Qz2488 Qz3068 Qz306a Qz60b Qze3 Qz5 Qz1fc7 Qz1e Qzc Qz3b9.
Import Qz234d.
Import Qz3060.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz306b Qz30ae.
Local Opaque evaluate guest_table guestAst.
End Qz30ec.

Module Qz30ed.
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
Import ListNotations.
Import Qzd65 Qz1f3e Qz1c09 Qz1c13 Qz1f38 Qz21ab Qz8b7 Qz1684 Qz1735 Qzd52 Qz1da Qz2e5 Qz5d5 Qz1683 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz2fba Qz22f1 Qz247c Qz303c Qz306b Qz3068 Qz30b4 Qze97 Qz1700 Qz670 Qzc08 Qz1e Qz159 Qzc0d.
Import Qz30e3 Qz308e.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qz30e4 Qz30ae Qz30ec.
Local Opaque evaluate guestAst.
End Qz30ed.

Module Qz30ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b1e Qz1f3e Qz20c4 Qz2090 Qz8b7 Qz450 Qz1893 Qz188f Qz1899 Qz189f Qz44f Qz1a9 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz1376 Qz8c Qz3d1 Qz8b1 Qz127b Qz23 Qz189a Qzd52 Qz1ba Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2ac Qz1b65 Qz5d5 Qz5f7 Qz10 Qz15af Qz1b42 Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz2fba Qz30bd Qz30e5 Qz24ba Qz248b Qz303c Qz24bc Qz2489 Qz248c Qz306b Qz30e4 Qz3068 Qz30e6 Qz30e7 Qz1981 Qz1377 Qze3 Qzf0d Qz5 Qz1e Qzc Qz3b9 Qz1375 Qz63.
Import Qz234d.
Import Qz306a Qz1f4a.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz30e8 Qz30ae Qz30ec Qz30ed.
Local Opaque evaluate guest_table guestAst.
End Qz30ee.

Module Qz30ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3e Qz20c4 Qz208f Qz8b7 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz127b Qz23 Qz31b Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz5d5 Qz10 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz1afa Qz81 Qz54 Qz2fba Qz2f9d Qz234d Qz303c Qz24bc Qz306b Qz30e4 Qz30e8 Qz1dc1 Qz5 Qz1e Qzc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz30e9 Qz30ae Qz30ec Qz30ed Qz30ee.
Local Opaque evaluate guest_table guestAst.
End Qz30ef.

Module Qz30f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz1e6f Qz44f Qz1a9 Qz1b4 Qz8b1 Qz127b Qz15aa Qzd52 Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz54 Qz55 Qz2fba Qz305f Qz2f9d Qz234e Qz3061 Qz234c Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3060.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz30ea Qz30ae Qz30ec Qz30ed Qz30ee Qz30ef.
Local Opaque evaluate guest_table guestAst.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


End Driver.
End Qz30f0.

Module Qz30f1.
Import Qz30ba Qz30cc Qz30c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz1cfe Qz20f7 Qz269e Qz21c0 Qz1f0e Qz8b7 Qz3 Qz17c Qz1 Qz1c21 Qz2ee Qz1a9 Qz480 Qzd52 Qz473 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz308e Qz30b5 Qz1576 Qz165f Qz1828 Qz5 Qzc Qz1577 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma launch_dispatch_snapshot (s u:S) op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->(Q t /\Qz30c9.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u /\Qz30c9.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(launch_bundle_dispatch cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P & _) & Err);exact(conj P Err). }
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
exact(account_snapshot_frame s t (set_locals (locals s) z) bs tx Fin
(proj2(proj1(Step h t _ At En Hr I (fun _ _=>Fin))))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout & Snap) & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(account_snapshot_frame s last u bs tx End _).
refine(account_snapshot_trans s entry last bs tx (account_snapshot_frame s t entry bs tx Fin Snap) _).
exact(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last
(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
D B (fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End Qz30f1.

Module Qz30f2.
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
Import Qzd65 Qz22d7 Qz8b7 Qzd4 Qz3 Qz1 Qz184e Qz4a Qzd52 Qz18 Qz2ac Qz81 Qz30ca Qz30d3 Qz30c9 Qz1c36 Qzdd3 Qze99 Qze97 Qz5 Qz670 Qz1e Qz8f2 Qz6a5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
message_table_regions bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)
H D B Own Before After Keep.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i J;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;apply Keep;lia.
Qed.

Theorem transient_journal_snapshot {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->floored_rows s bs pl rows n bo arr tx rowfloor log kbuf address (BuilderKeyBuffer buf) msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 64=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
((exists value,has_word s(strlit "value")value /\reached Qz1e.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1e.entry_call start(function_body guestFn_jdel)s /\
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros Ms (prior & (rn & N & _ & D & _ & R & O & _) & _) Before After Slot T K Cases Post.
set(owns:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Own:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen
ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te _).
left;exists (block_key_address bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log tab (block_key_address bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(region_snapshot s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+ destruct(transient_region_entry s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(account_snapshot_trans s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp log journal_bytes R H De Be Own Before After (fun a E Gap=>Jf a (or_introl E) ltac:(lia))) _).
refine(account_snapshot_frame en fin t bs tx Ft _).
refine(tx_mutation_snapshot en fin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 64 52 56 8) tab rv Pen
ltac:(cbn;auto 10) Se (path_mapped _ _ _ _ Ms AtE) Te _).
now right.
Qed.
End Qz30f2.

Module Qz30f3.
Import Qz137b.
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
Import Qzdef Qz2ef Qz4f5 Qz1c6 Qz1c32 Qz1c46 Qz1c25 Qz1c0f Qz1c44 Qz101e Qz8b7 Qz3 Qz1 Qz1262 Qz16a Qz1384 Qz1386 Qz1531 Qz184e Qz1270 Qz11ff Qzd52 Qz18 Qzdf7 Qz9d Qz67 Qz2ac Qz102a Qz1024 Qze1 Qz31e Qz1c3b Qz81 Qzf19 Qz30f2 Qz30c9 Qze3 Qze97 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1530 Qz159 Qz8f Qz14fd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.


Import list.
Import alist.




Lemma key_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)52 ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & H & _).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem transient_tail_snapshot {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1e.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->Qz30c9.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz81.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(account_snapshot_trans u en _ bs tx (account_snapshot_frame u u en bs tx eq_refl (account_snapshot_start u bs tx)) _).
refine(account_snapshot_frame en z (empty_locals(set_locals(locals u)z)) bs tx eq_refl _).
refine(transient_journal_snapshot start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ (runtime_msg_state_frame (empty_locals(set_locals(locals u)z)) z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;exact(conj Visit Body).
Qed.
Theorem transient_snapshot {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->Qz30c9.account_snapshot e t bs tx.
Proof.
intros builder P M0 At (Early & _) KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
pose proof(key_snapshot e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W R)as Pair2.
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-Qz30c9.account_snapshot _ ?last _ _=>
pose proof(runtime_msg_state_frame last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(account_snapshot_frame e t2 last bs tx eq_refl _) end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(account_snapshot_trans e x2 t2 bs tx Pair2 _).
exact(transient_tail_snapshot start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before After K2 R2 Ey Tables2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with |-Qz30c9.account_snapshot _ ?last _ _=>
pose proof(runtime_msg_state_frame last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(account_snapshot_frame e t4 last bs tx eq_refl _) end.
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
refine(account_snapshot_trans e x2 t4 bs tx Pair2 _).
refine(account_snapshot_trans x2 x5 t4 bs tx _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log journal_bytes RM2 _ (eq_trans D5 D4') (eq_trans B5 B4) ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After (fun a E _=>Keep a E)).
unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(transient_tail_snapshot start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz30f3.

Module Qz30f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qze71 Qze6b Qz4f5 Qz1f13 Qz1bf8 Qz1cfe Qz1c48 Qz1c32 Qz1c24 Qz1c47 Qz1c27 Qz1f2c Qz1c26 Qz8b7 Qzd4 Qz3 Qz2b5 Qz1387 Qz184e Qz4a Qzde Qz11ff Qzd52 Qz473 Qz1019 Qz18 Qzdf7 Qz1aee Qze89 Qz2ac Qz123e Qz1024 Qze93 Qz81 Qz55 Qz30cb Qz30f3 Qz30f2 Qz30c9 Qz1483 Qz1701 Qze3 Qz5 Qz670 Qz1238 Qz1010 Qz1e Qz1577 Qz8f2 Qz6ac Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem tstore_snapshot {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
Q t /\Qz30c9.account_snapshot h t bs tx /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\startup_stack t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\Qz30c9.account_snapshot h x bs tx /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _).
refine(account_snapshot_trans h x y bs tx PairX
(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log journal_bytes RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj (account_snapshot_start h bs tx)(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _ & MaxX & _).
refine(account_snapshot_trans h x z bs tx PairX
(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log journal_bytes RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity) Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(top & _ & _ & _ & Ptr & _).
refine(account_snapshot_trans h x z bs tx PairX
(heap_interval_accounts x z bs pl rows n bo arr tx log builder msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz1238.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(account_snapshot_trans h x z bs tx PairX _).
refine(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl (account_snapshot_start x bs tx)) _).
exact(transient_snapshot start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz30f4.

Module Qz30f5.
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
Import extra.
Import Qzd65 Qz24dd Qz24dc Qz1f0e Qz1c32 Qz8b7 Qzd4 Qz1d10 Qz152d Qz1387 Qz1528 Qz184e Qz1a9 Qzde Qz1aac Qz1aad Qzd52 Qz18 Qz2ac Qze93 Qz81 Qzf19 Qz55 Qz30cb Qz30bd Qz30f4 Qz30c9 Qze97 Qz5 Qz1e Qz6a5 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
Qz30c9.account_snapshot s y bs tx.

Lemma dispatch_snapshot_keep {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in
forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q; intros x y [F0|(_ & D0 & B0 & Keys & _)] Mem (RM & Snap).
- split;[exact(runtime_msg_state_frame x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(account_snapshot_frame s x y bs tx F0 Snap)].
- split.
+ exact(proj1(peers_low bs pl rows n bo arr tx log builder msg fence first x x y
(conj RM(read_peers_frame x x bs tx msg eq_refl)) D0 B0 (fun key J=>Keys key (in_or_app _ _ _ (or_introl J))) Mem)).
+ refine(account_snapshot_trans s x y bs tx Snap
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.

Theorem tstore_dispatch_snapshot input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start frame_dispatch_call s ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
caller_table_links s ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(dispatch_snapshot_keep s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
refine(placed_rows_dispatch Q Keep Qz1e.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Site Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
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
destruct(tstore_snapshot start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r
M Hit Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Snap & Same & St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RB & _) & _).
exact(conj RB(account_snapshot_trans s h y bs tx (account_snapshot_frame s s h bs tx Eq (account_snapshot_start s bs tx)) Snap)).
Qed.
End Qz30f5.

Module Qz30f6.
Import Qz30d3 Qz30c9 Qzf19 Qze97.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz18d Qz1c6 Qz1cfc Qz1f0a Qz1f0d Qz1c13 Qz1f00 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzde Qz18 Qzdf2 Qz1374 Qz3d2 Qz54 Qz6f5 Qz679 Qz1cfb Qz5 Qzc08 Qz6a5 Qz149 Qzd3 Qz159 Qzebc Qze0c Qz4f.
Import Qz218c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.
Theorem warm_address_snapshot {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first r addr ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Qz30c9.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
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
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
refine(account_snapshot_frame s fin t bs tx FrT _).
refine(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
refine(nonblock_mutation_snapshot en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (table_address r) rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl) S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.

Theorem warm_charge_snapshot {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first r addr c ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Qz30c9.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
refine(account_snapshot_frame s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(account_snapshot_frame s fin u bs tx Inner _).
refine(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
exact(warm_address_snapshot en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(account_snapshot_start s bs tx).
Qed.

Lemma local_warm_snapshot {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->Qz30c9.account_snapshot s t bs tx.
Proof.
intros M(N & Ix & LF & LH) Addr Cw E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
refine(account_snapshot_frame s z t bs tx Ft _).
refine(account_snapshot_trans s en z bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) _).
exact(warm_charge_snapshot en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) M Act S168 S152 eq_refl eq_refl Body).
Qed.
End Qz30f6.

Module Qz30f7.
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
Import Qz1c5b Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz20f7 Qz22f5 Qz8d7 Qz8b7 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz1c5a Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c51 Qz1c4f Qz1c4d Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qzf19 Qz203d Qze3 Qze99 Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qzddd Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Lemma dispatch_witness_tri (base:word 64) input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account)s ->
witness_cache_after_workspaces start base ->owns base 40 ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz) Read.
destruct(witness_dual input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(dispatch_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

Local Lemma tracked_account (base:word 64) input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
reached Qz1e.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
returning_witness_tables root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(returning_account_frame_k input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(owning_state_frame u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(cache_tracked_below base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C) Opt.
destruct Mode as[(Kp & Kb)|(Kp & Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns
Ms At A B C BsR TxR MsgR (table_resident_key_frame s en tx 8 20 key Fr Kp)
(table_resident_key_frame s en bs 72 20 key Fr Kb)(Ad key Ka) Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(cache_tri_optional_account_tables base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem dispatch_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,(account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key) ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka
(dispatch_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz30f7.

Module Qz30f8.
Import Qz30d7 Qz30f6 Qz30c9 Qz30cb Qzd65.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz1eff Qz1f02 Qz1f0c Qz2180 Qz1cfe Qz20f7 Qz218c Qz218f Qz1c32 Qz2188 Qz1f00 Qz8b7 Qze68 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz184e Qz1a9 Qz4a Qzc14 Qz23 Qz1305 Qzd52 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz11c8 Qz129a Qz54 Qz55 Qz30f7 Qze3 Qz5 Qz1cf9 Qz1e Qz1577 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem account_storage_tail input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
witness_cache_after_workspaces start ws ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let C:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
lower<=clock z ->Rows en ->C en ->(startup_stack z ev rec /\Rows z /\C z) /\Qz30c9.account_snapshot en z bs tx) ->
Rows h ->C h ->(startup_stack t ev rec /\Rows t /\C t) /\(Qz30c9.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>Qz30c9.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Prior Dom Byte W.
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->operand_heap x y ->Snap y).
{ intros x y R X (_ & D0 & B0 & W);exact(Advance x y R X D0 B0 W). }
pose proof(account_snapshot_start h bs tx)as Start.
assert(Transport:forall x y,state_frame y=state_frame x ->
(startup_stack x ev rec /\Rows x /\C x) /\(Snap x) ->(startup_stack y ev rec /\Rows y /\C y) /\(Snap y)).
{ intros x y Eq ((St & Rx & Cx) & Prev).
split;[|exact(account_snapshot_frame h x y bs tx Eq Prev)].
split;[exact(startup_stack_data x y ev rec(f_equal (@memory_globals _)Eq)St)|].
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(placed_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,operand_heap x y ->C x ->C y).
{ intros x y (G & Dom & Byte & Keep) (Placed & Cache).
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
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
as[(DoneInv & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj (operand_rows h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(operand_rows h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(operand_rows u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(DoneInv & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj (operand_rows u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(operand_rows u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte (proj2(proj2(stack_phrase_catalog_footprint chg u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf)))). }
split;[exact(proj1(stack_phrase_catalog_footprint chg u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf))|].
split;[|exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Lf C3cache)].
exact(rows_stack_step chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Lf Before After Rows3). }
pose proof(rows_stack_step chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Logic.I Before After Rows3)as Rows4.
pose proof(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Logic.I C3cache)as C4cache.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte (proj2(proj2(stack_phrase_catalog_footprint chg u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I)))). }
pose proof(account_snapshot_trans h u4 u5 bs tx Snap4
(local_warm_snapshot u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5))as Snap5.
pose proof(local_warm_placed u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) C4cache A4 C4 E5)as C5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(bal_warm_rows u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") floor kbuf address lo items M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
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
apply(Transport last l3 Ft).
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
assert(RowsE:Rows en)by exact(rows_frame_step u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(placed_frame_eq u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(startup_stack z ev rec /\Rows z /\C z) /\Qz30c9.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia) RowsE Cen).
- pose proof(get_account_snapshot input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge
(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w (or_introl(or_intror(conj Hi Fit))) Kaddr)as Sz.
split;[|exact Sz].
assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(dispatch_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia) Work Sponge _ (or_introl(conj Kp Kb)) Kaddr (proj2 Cen) (proj1 Cen)). }
exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qze3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ & Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(startup_stack_data z u6 ev rec eq_refl (proj1 HZ))as St6.
split.
2:{
pose proof(account_snapshot_trans h en z bs tx (account_snapshot_frame h u5 en bs tx eq_refl Snap5) Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
refine(Advance u6 last _ (account_snapshot_frame h z u6 bs tx eq_refl Pass) Dom Byte
(proj2(proj2(stack_phrase_catalog_footprint T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(rows_frame_step z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl (proj1(proj2 HZ))). }
split;[exact(proj1(stack_phrase_catalog_footprint T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(placed_frame_eq z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl (proj2(proj2 HZ)))). }
exact(rows_stack_step T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf Before After
(rows_frame_step z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl (proj1(proj2 HZ)))).
Qed.
End Qz30f8.

Module Qz30f9.
Import Qzf19 Qz8c5.
Import Qz30cb Qz30d4 Qz30c9 Qze97 Qzd65 Qz6a5 Qz31e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qz4f5 Qz1c6 Qz2184 Qz1cfe Qz1c32 Qz1c46 Qz3 Qz1 Qz150 Qz16a Qz184e Qze50 Qzcdf Qzd52 Qz127e Qz18 Qz3b5 Qz67 Qz2ac Qzef Qz55 Qzdee Qzcde Qz5 Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Theorem get_code_snapshot {F}(s t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:
let buf:=block_key_address bs in
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Qz30c9.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_ & (_ & _ & _ & _ & _ & (hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
assert(Interval:forall x y:state 64 F,
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
memaddrs y=memaddrs x ->be y=be x ->
(forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->
Qz30c9.account_snapshot x y bs tx).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Dom Byte K.
refine(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ W=>W) Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Interval s t Prefix D B(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:floored_rows en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(operand_rows s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))))). }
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
pose proof(key_buffer_rows entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around
(rows_frame_step en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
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
pose proof(code_mark_rows u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After (rows_frame_step z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck) Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(account_snapshot_trans s mid t bs tx _
(Interval mid t Imid D B(fun c _=>f_equal (fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(account_snapshot_trans s u mid bs tx _
(transaction_read_snapshot u mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 40 52 56 8) "k" buf
(Qzf19.runtime_msg_state_frame z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
ltac:(cbn;auto 8) Mu Key Write)).
refine(account_snapshot_frame s z u bs tx eq_refl _).
refine(account_snapshot_trans s en z bs tx
(Interval s en Prefix De Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))) _).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom & _ & Byte & _).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End Qz30f9.

Module Qz30fa.
Import Qz30d7 Qz30f9 Qz30c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz2185 Qz2180 Qz2221 Qz218c Qz2191 Qz182f Qz1c32 Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz184e Qz1a9 Qz23 Qz1299 Qz1296 Qzd52 Qz12bc Qz24f0 Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qzf19 Qz54 Qz30f7 Qz302f Qz308e Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173.
Open Scope N_scope.
Import Qz30b9 Qz30b8 Qzc08.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem relative_ext_storage input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\ Qz30c9.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
assert(Get:reached frame_dispatch_call sys(function_body guestFn_get_account)en).
{ eapply reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(placed_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(dispatch_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first
D Sys Get U P Body ltac:(lia) Work Sponge target (or_introl(conj Kp Kb)) Kaddr (proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(get_account_rows input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge Before After target Kp Kb Kaddr
(rows_frame_step ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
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
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2 (rows_frame_step z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
split.
{ pose proof(get_code_placed en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2
(placed_frame_eq z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(placed_frame_eq z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(get_account_snapshot_mode input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge
RMen target (or_introl(conj Kp Kb)) Kaddr)as Sacc.
pose proof(get_code_snapshot en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2 (rows_frame_step z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(account_snapshot_trans ex en ef bs tx
(account_snapshot_frame ex ex en bs tx eq_refl(account_snapshot_start ex bs tx)) _).
refine(account_snapshot_trans en en2 ef bs tx (account_snapshot_frame en z en2 bs tx eq_refl Sacc) _).
exact(account_snapshot_frame en2 z2 ef bs tx (eq_trans Ft1(eq_trans Ft2 Final)) Scode). }
apply(rows_frame_step last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(rows_frame_step last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(rows_frame_step u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(rows_frame_step z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.

Lemma bundle_ext_read input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
fixed_read_seed ex bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
pinned_bundle cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations ex ef bs tx msg fence first /\
pinned_bundle cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X /\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work (key & Floor & Order & (RM & Cache & Idx) & Addr & Lookup) Run
(RT & item & address & inner & Pc & Gaps & Loc & High & Rows & Sep).
assert(Keep:preserves_reservations ex ef bs tx msg fence first).
{ intros own R;exact(proj1(receipt_ext_packet X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first key
D (reached_trans _ _ _ _ _ _ Sys Visit) U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(relative_ext_storage input ctxt s0 k sys ex ef v lower first(n2w 0)address(pin_floor tx cacheTag)inner bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first key ws item kb
D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post & Next & Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End Qz30fa.

Module Qz30fb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz218c Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz1a9 Qzd52 Qz127e Qzdf7 Qz5d5 Qz81 Qz11c8 Qz129a Qz30fa Qz30c9 Qze97 Qz5 Qz1e Qz8f2 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem dispatch_ext_storage input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first /\
floored_rows ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\ Qz30c9.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(relative_ext_storage input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb
D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr (or_introl(conj High Fit)) Run Work Pc).
Qed.
End Qz30fb.

Module Qz30fc.
Import Qz1577 Qz30d7 Qz30f6 Qz30c9 Qz30cb Qzd65.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz1f0c Qz1f04 Qz1f03 Qz1cfe Qz20f7 Qz218c Qz218f Qz1c32 Qz2188 Qz1f00 Qz12d2 Qz8b7 Qze68 Qzd4 Qz1 Qz450 Qz184e Qzc14 Qz127b Qz23 Qz1305 Qzd52 Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz679 Qze3 Qz5 Qz1e Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem copy_charge_storage input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let Place:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Place h ->floored_rows h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
Qz30c9.account_snapshot h t bs tx /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Place t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,Qz30c9.account_snapshot h u bs tx /\reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Place u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>Qz30c9.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Prior Dom Byte W.
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->operand_heap x y ->Snap y).
{ intros x y R X (_ & D0 & B0 & W);exact(Advance x y R X D0 B0 W). }
pose proof(account_snapshot_start h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,operand_heap x y ->Place x ->Place y).
{ intros x y (G & Dom & Byte & Keep) (Placed & Cache).
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros ptr _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(operand_rows h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(operand_rows h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(account_snapshot_frame h l3 t bs tx F3 (Advance u3 l3 Rows3 Snap3 Dom Byte
(proj2(proj2(stack_phrase_catalog_footprint copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf))))). }
split.
2:{ split.
{ exact(rows_frame_step l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3 (rows_stack_step copy_charge u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Lf Before After Rows3)). }
{ exact(placed_frame_eq l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3 (placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Cache3)). } }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(rows_stack_step copy_charge u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Logic.I Before After Rows3)as Rows4.
pose proof(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Cache3)as Cache4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(bal_warm_rows u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") floor kbuf address lo items
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 Before After Rows4)as Rows5.
pose proof(local_warm_placed u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) Cache4 A4 C4 E5)as Cache5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte (proj2(proj2(stack_phrase_catalog_footprint copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I)))). }
pose proof(account_snapshot_trans h u4 u5 bs tx Snap4
(local_warm_snapshot u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc")
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End Qz30fc.

Module Qz30fd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f04 Qz1f07 Qz21a5 Qz1cfe Qz165e Qz12d2 Qze68 Qzd4 Qz3 Qz1b25 Qz1f06 Qz4a Qzde Qz127b Qz473 Qz477 Qz1b51 Qz18 Qz1374 Qze6a Qz2ac Qze93 Qz31e Qz81 Qz479 Qz55 Qz5 Qz1cf9 Qz12c1 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,operand_heap x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,checked_effects(effect_function stack_effect 3)copy_pc=true ->
mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(copy_pc,x)=(r,y) ->launch_flow r ->Q x ->Q y.
Definition copy_storage_end_inv (x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Q x.

Lemma buffer_storage_end (x z:state 64 F) args p ls rt r:
panSem.code x=guest_table ->copy_storage_end_inv x ->copy_span x ev args ->
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_storage_end_inv z.
Proof.
intros Cy (J & Buf & Cell) Span En Body Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(rj_window_write x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(buffer_fields_transfer x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold gas_cell;apply High;unfold buffer_offset in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Keep x z (conj G(conj D(conj B Low))) Cell).
Qed.

Lemma copy_storage_end (x z:state 64 F) r:
mapped x ->copy_storage_end_inv x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_storage_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_storage_end_inv).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & K);exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(Keep s t (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_storage_end u y args p ls rt o (proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ (reached_root _ _)B E Lf).
- destruct(Guard _ _ (reached_root _ _)B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(Pc y z r CheckPC My Fr (proj1(proj1(proj1 I))) R Lf K).
Qed.
End Window.
End Qz30fd.

Module Qz30fe.
Import Qz30c9 Qz30cb Qzd65 Qz1abc Qz1b1e Qz1577.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b BBCopy Qz1cfc Qz1f04 Qz1f05 Qz21a3 Qz20bb Qz20c0 Qz20c1 Qz1f07 Qz1d02 Qz1cfe Qz218c Qz219e Qz1c32 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qz1c1f Qze05 Qzf98 Qz1d05 Qz44f Qz184e Qz1a9 Qz4a Qzde Qz127b Qz23 Qzd52 Qz473 Qz477 Qz1bef Qz24ec Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz31e Qz81 Qz11c8 Qz55 Qz30fc Qz30fd Qz30fb Qz679 Qze3 Qz5 Qz1e Qz12c1 Qz8f2 Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem copy_handler_storage input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys fb h ->copy_ready h ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let Place:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows h ->Place h ->(startup_stack t ev rec /\Rows t /\Place t) /\Qz30c9.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>Qz30c9.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y (_ & (_ & _ & _ & _ & _ & RM & _) & _) Prior Dom Byte W.
refine(account_snapshot_trans h x y bs tx Prior
(interval_accounts x y bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) RM (fun _ _ Z=>Z) Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_storage input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT & Done)|(Warm & x & last & a1 & b1 & SnapX & S & M & Bf & Ba & Bx & RowsX & CacheX & Addr & Rx & F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1e.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_rows start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(placed_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge Fr Gap Q RM Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:writer_seen fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply HighZ.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
destruct(dispatch_ext_storage input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w ws item kb
D Sys (reached_trans _ _ _ _ _ _ At In) U P ltac:(lia) Sponge KeyGap After
(rows_frame_step y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)
RM CodeCache Idx Order Kaddr Hi Fit Body Work
(placed_frame_eq y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ & RowsZ & Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in *.
assert(ReachedExp:reached Qz1e.entry_call start expand_body ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start ue C ReachedExp)as(amount & Arg & Small).
destruct(expand_facts ue y ev rec amount rv M Fr Gap Ba Bf (proj1(proj1(proj1(proj2 Bx)))) Arg Small Eval)as(_ & _ & _ & _ & _ & LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(account_snapshot_trans h en z bs tx (account_snapshot_frame h y en bs tx Frame Sy) Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Ready h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st /\Place st /\Snap st).
assert(Keep:forall x y,operand_heap x y ->Qp x ->Qp y).
{ intros x0 y0 H (R0 & P0 & S0);split.
- exact(operand_rows x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G & Dom & Byte & K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(placed_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,checked_effects(effect_function stack_effect 3)copy_pc=true ->
mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(copy_pc,x)=(r,y) ->launch_flow r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1 (R1 & P1 & S1);split.
- exact(rows_stack_step copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom & _ & Byte & _).
exact(Advance x0 y0 R1 S1 Dom Byte
(proj2(proj2(stack_phrase_catalog_footprint copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(copy_storage_end h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(conj(rows_frame_step z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)
(conj (placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(account_snapshot_frame h z u bs tx eq_refl Sz)))))
Span Tail Good)as(Last & _ & Rf0 & Pf0 & Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(account_snapshot_frame h fin t bs tx EndFrame Sf0)].
split;[exact(startup_stack_data fin t ev rec (f_equal (@memory_globals _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(rows_frame_step fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0)
(placed_frame_eq fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End Qz30fe.

Module Qz30ff.
Import Qz30f5 Qz30c9 Qze97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz1cfc Qz218c Qz1f0e Qz217d Qz20ba Qz1c32 Qz3 Qz1899 Qz1d05 Qz189f Qz44f Qz184e Qz1a9 Qz4a Qz23 Qzd52 Qz473 Qzf21 Qz18 Qz186f Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qze93 Qz81 Qz11c8 Qz54 Qz30f8 Qz30fb Qz1981 Qze3 Qz5 Qz1c5c Qz1e Qz8f2 Qz4f.
Import BBCopy Qz127b Qz8b1 Qz30fe.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.

Theorem account_dispatch_with_snapshot input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->(Rows t /\C t) /\(Qz30c9.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1 X0)as St.
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & _).
assert(Byte:List.In op simple_ops)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached frame_dispatch_call s (function_body(simple_decl op)) h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
(startup_stack y ev rec /\Rows y /\C y) /\(Qz30c9.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t /\Q t /\startup_stack t ev rec).
{ refine(placed_rows_dispatch Q (fun x y Frame W P0=>dispatch_snapshot_keep s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)
frame_dispatch_call s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte (reached_root _ _) Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H & Ry & _) & Snap).
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(conj Ry(conj _ H)).
exact(conj RM(account_snapshot_trans s h y bs tx (account_snapshot_frame s s h bs tx E(account_snapshot_start s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(simple_placed_cache frame_dispatch_call s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte (reached_root _ _) Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H & _ & Cy) & _);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(placed_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(ReadyH:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
exact(copy_handler_storage input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(account_storage_tail input ctxt s0 k _ bal_tail bal_charge false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_balance_shape(proj1 account_tails_checked) account_charge_checked At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E) Rh Ch0).
- exact(account_storage_tail input ctxt s0 k _ Qz1cfc.hash_tail bal_charge false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E) Rh Ch0).
- refine(account_storage_tail input ctxt s0 k _ size_tail size_charge true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_ & Jen & _ & (RM & CacheCode & Idx) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D (Qze3.reached_trans _ _ _ _ _ _ At AtCode) U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(dispatch_ext_storage input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w ws item kb
D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz & Rz & SnapZ).
exact(conj (conj (proj1(proj1(proj1 Jz)))(conj Rz Cz)) SnapZ).
Qed.

Theorem account_dispatch_storage input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->copy_ready s) ->placed_frame_buffer s ev ->
reached Qz1e.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->Rows t /\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(account_dispatch_with_snapshot input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items
D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End Qz30ff.
