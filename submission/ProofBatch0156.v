From Candidate Require Import ProofBatch0008 ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0153 ProofBatch0154 ProofBatch0021 ProofBatch0155 ProofBatch0064 ProofBatch0042 ProofBatch0119 ProofBatch0010 ProofBatch0011 ProofBatch0012 ProofBatch0009 ProofBatch0015 ProofBatch0016 ProofBatch0013 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0019 ProofBatch0020 ProofBatch0067 ProofBatch0040 ProofBatch0041 ProofBatch0039 ProofBatch0028 ProofBatch0033 ProofBatch0052 ProofBatch0024 ProofBatch0018 ProofBatch0038 ProofBatch0006 ProofBatch0023 ProofBatch0075 ProofBatch0068 ProofBatch0071 ProofBatch0136 ProofBatch0079 ProofBatch0069 ProofBatch0137 ProofBatch0133 ProofBatch0114 ProofBatch0055 ProofBatch0129 ProofBatch0076 ProofBatch0070 ProofBatch0094 ProofBatch0047 ProofBatch0125 ProofBatch0104 ProofBatch0130 ProofBatch0103 ProofBatch0043 ProofBatch0054 ProofBatch0084 ProofBatch0066 ProofBatch0053 ProofBatch0073 ProofBatch0034 ProofBatch0112 ProofBatch0061 ProofBatch0078 ProofBatch0063 ProofBatch0046 ProofBatch0065 ProofBatch0124 ProofBatch0093 ProofBatch0062 ProofBatch0077 ProofBatch0057 ProofBatch0051 ProofBatch0128 ProofBatch0105 ProofBatch0044 ProofBatch0030 ProofBatch0026 ProofBatch0060 ProofBatch0138 ProofBatch0131 ProofBatch0072 ProofBatch0074 ProofBatch0145 ProofBatch0146 ProofBatch0058 ProofBatch0106 ProofBatch0036 ProofBatch0045 ProofBatch0022 ProofBatch0025 ProofBatch0092 ProofBatch0050 ProofBatch0037 ProofBatch0089 ProofBatch0150 ProofBatch0151 ProofBatch0081 ProofBatch0029 ProofBatch0087 ProofBatch0147 ProofBatch0080 ProofBatch0149 ProofBatch0126 ProofBatch0139 ProofBatch0059 ProofBatch0056 ProofBatch0118 ProofBatch0096 ProofBatch0132 ProofBatch0088 ProofBatch0102 ProofBatch0097 ProofBatch0091 ProofBatch0095 ProofBatch0123 ProofBatch0127 ProofBatch0116 ProofBatch0134 ProofBatch0086 ProofBatch0140 ProofBatch0111 ProofBatch0049 ProofBatch0027 ProofBatch0048 ProofBatch0099 ProofBatch0083 ProofBatch0082 ProofBatch0090 ProofBatch0017 ProofBatch0035 ProofBatch0101 ProofBatch0122 ProofBatch0120 ProofBatch0100 ProofBatch0098 ProofBatch0031 ProofBatch0032 ProofBatch0117 ProofBatch0121 ProofBatch0135 ProofBatch0115 ProofBatch0110 ProofBatch0141 ProofBatch0142 ProofBatch0144 ProofBatch0148 ProofBatch0152 ProofBatch0143.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel Parameters.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Stdlib Require NArith List Lia Bool Relations ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
From InitE Require Parameters.

Module Qz4080.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz3f77 Qz3f7e Qz3f85 Qzfc Qzf6 Qz106 Qz2b7 Qz3f88 Qz3f86 Qz4073 Qz4071 Qz4072 Qz4074 Qz4075 Qz4076 Qz4077 Qz3f8a.
Import Qz12fe Qz1d0 Qz7f8 Qz3f99.

Import Qz784 Qz2e32 Qz2e33 Qz2e34.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Local Abbreviation spec_ok F:=(@Qz3f75.spec_ok F).
(** * The check of the size of the block access list *)
(** ** Functions that change neither memory nor globals *)
Definition quiet (n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v k,k<=n ->kr v w k.
Lemma shapes_match (ps:list (mlstring*shape)) (vs:list (panSem.v 64)):List.map snd ps=List.map (shape_of (a:=64)) vs ->LIST_REL (fun p v=>snd p=shape_of v) ps vs.
Proof. revert vs;induction ps as [|p ps IH];intros [|v vs] E;try discriminate E;[constructor|injection E as E1 E2;constructor;[exact E1|exact(IH vs E2)]]. Qed.
Lemma quiet_ok F d f ps body sh n:FLOOKUP guest_table f=Some (ps,(body,sh)) ->ALL_DISTINCT (MAP fst ps)=true ->@fine_budget F statement_steps body n ->returning_frame_reader d f=true ->spec_ok F f (quiet n).
Proof.
intros D Nd B R ps' body' sh' D' s w vs kx kr M W L Sh [Hx Hr] r t k E Nt K;rewrite D in D';injection D' as <- <- <-.
pose proof(B s r t k M E Nt K) as Le;destruct r as [[]|];try exact(Hx k Le).
exists w;split;[|exact(Hr _ _ Le)].
assert(Lk:lookup_code guest_table f vs=Some(body,(FEMPTY |++ ZIP (map fst ps,vs),sh))).
{ unfold lookup_code;rewrite D,Nd;cbn [andb];match goal with |- context[bool_decide ?P]=>rewrite (proj2 (bool_decide_spec P) (shapes_match ps vs Sh)) end;reflexivity. }
pose proof(returning_frame_reader_sound body s (fun u=>memory u=memory s /\globals u=globals s) d (proj1 M) f vs body _ sh R Lk) as Q.
destruct(Q s t _ (reached_root body s) E (conj eq_refl eq_refl)) as [Qm Qg].
destruct W as [Wm Wg];split;[exact(eq_trans Qm Wm)|intro x;etransitivity;[exact(f_equal (fun g=>FLOOKUP g x) Qg)|exact(Wg x)]].
Qed.
Definition has_cost:N:=1255862677188.
Definition divide_cost:N:=2303.
Definition check_table:specs:=[(strlit "htab_item",item_spec);(strlit "htab_has",quiet has_cost);(strlit "udiv",cost_only divide_cost)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In (f,n) sharp_rows.
Proof. exact(sharp_listed_in sharp_rows f n). Qed.
Lemma check_table_ok F:@Qz3f75.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(item_ok F).
- assert(D:exists ps sh,FLOOKUP guest_table (strlit "htab_has")=Some(ps,(function_body guestFn_htab_has,sh))) by (vm_compute;do 2 eexists;reflexivity).
destruct D as (ps & sh & D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as <- _;reflexivity| |vm_compute;reflexivity].
exact(Qz3fac.sharp_row_sound F _ _ (price_in (strlit "htab_has") has_cost ltac:(vm_compute;reflexivity)) _ _ _ D).
- assert(D:exists ps sh,FLOOKUP guest_table (strlit "udiv")=Some(ps,(function_body guestFn_udiv,sh))) by (vm_compute;do 2 eexists;reflexivity).
destruct D as (ps & sh & D);refine(cost_only_ok F _ _ _ _ _ D _).
exact(Qz3fac.sharp_row_sound F _ _ (price_in (strlit "udiv") divide_cost ltac:(vm_compute;reflexivity)) _ _ _ D).
Qed.
(** ** Rounds that read a word of an array *)
Definition rowed (d:word 64) (k:N):Prop:=k=0 \/domain_low<=w2n d /\w2n d+8*(k-1)+8<=domain_top.
Lemma rowed_step (d c:word 64):rowed d (w2n c) ->w2n c<1000000000000 ->ordinaryDomain (d+c*n2w 8)%w ->rowed d (w2n c+1).
Proof.
intros L Small A;apply cell_in in A.
assert(Ec:w2n (c*n2w 8)%w=w2n c*8) by (unfold word_mul;rewrite w2n_n2w;change (w2n (n2w 8:word 64)) with 8;apply N.mod_small;change (dimword 64) with wrap;unfold wrap;lia).
right;destruct L as [Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0) by (apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0) in A;rewrite Z;lia.
- assert(Es:w2n (d+c*n2w 8)%w=w2n d+w2n c*8) by (rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,domain_top in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,domain_low,domain_top,rows_cap;lia. Qed.
(** Either no limit is known, and the words of memory give one, or the count of the table is small. *)
Definition short (lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t (i:word 64) lim:lim<=rows_cap ->rowed (word_at w (t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim (word_at w (t+n2w 24)%w) ->
w2n i<w2n (word_at w (t+n2w 24)%w) ->row_read t i w ->rowed (word_at w (t+n2w 48)%w) (w2n (i+n2w 1)%w) /\w2n (i+n2w 1)%w<=lim /\w2n (i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G [Bad|A];[lia|].
assert(Ei:w2n (i+n2w 1)%w=w2n i+1) by (apply step_word;unfold rows_cap,half in *;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in *;lia) A) as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as [->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first [match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k (function_body guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta [check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit function_body panLang.body].
Definition slot_env (j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim (sr:word 64) sc ad s i cap (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->short lim (word_at w (sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+check_round*(lim+1) ->kx k) ->
(forall (j it':word 64) k,k<=h+10+check_round*(lim+1) ->kn (slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it') g) w k) ->
goes check_table (Nat.add 20 n) (inner 0 (check_loop 0)) (slot_env (ValWord (n2w 0)) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it') g /\
rowed (word_at w (sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in *;lia|split;intro G].
+ destruct(Qz4071.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,has_cost in *;lia].
all:try reflexivity.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R) as (N1 & N2 & N3) end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,has_cost in *;lia]]].
+ apply Hn;unfold after,check_round in *;lia.
Qed.

(** One account costs a scan of its reads; [lim] bounds the accounts, [sub] the reads of one account. *)
Definition account_check (sub:N):N:=200+check_round*(sub+1).
Definition accounts_env (i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Definition reads_short (w:world) (sub:N):Prop:=forall sr,short sub (word_at w (sr+n2w 24)%w).
Theorem accounts_check n lim sub (t:word 64) (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w (strlit "bal_accounts")=Some (ValWord t) ->
short lim (word_at w (t+n2w 24)%w) ->reads_short w sub ->a<=h ->
(forall k,k<=h+10+account_check sub*(lim+1) ->kx k) ->
(forall (i it':word 64) k,k<=h+10+account_check sub*(lim+1) ->kn (accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g) w k) ->
goes check_table (Nat.add 60 n) (check_loop 0) (accounts_env (ValWord (n2w 0)) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g /\
rowed (word_at w (t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub) by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim) by (apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(Qz4071.signed_true i _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub) by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R) as (N1 & N2 & N3) end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with (lim:=sub) (h:=a1);[exact CapS|apply ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in *;lia|] end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
(** ** The whole function *)
Definition check_cap (lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short (w:world) (lim:N):Prop:=forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->short lim (word_at w (t+n2w 24)%w).
Theorem check_goes lim sub g w (kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->reads_short w sub ->(forall k,k<=check_cap lim sub ->kx k) ->
goes check_table 100 (function_body guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in *;lia].
match goal with E:wg w _=Some (panSem.Val (Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply accounts_check with (lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in *;lia|] end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,divide_cost in *;lia].
Qed.
Definition checked_cap:N:=18985472829246869253435455473400.
Lemma checked_value:check_cap rows_cap rows_cap=checked_cap.
Proof. vm_compute;reflexivity. Qed.
Theorem check_budget F:@fine_budget F statement_steps (function_body guestFn_validate_block_access_list_gas_limit) checked_cap.
Proof.
rewrite <-checked_value.
refine(abstract_budget check_table 100 _ [strlit "block_gas_limit"] _ (check_table_ok F) _).
intros [|g [|? ?]] w kx L Hx;try discriminate L.
refine(check_goes rows_cap rows_cap g w kx (N.le_refl _) (N.le_refl _) _ _ Hx);[intros t _|intro sr];left;reflexivity.
Qed.
Theorem access_check_scanned:phase_ok AccessCheck checked_cap.
Proof.
refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k D en r t j At M E Good Work.
exact(check_budget _ en r t j M E Good Work).
Qed.
End Qz4080.

Module Qz4081.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.

Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz124 Qz125 Qz116 Qz1ec Qz1f2 Qz1f4 Qz2b0 Qz2b2 Qz147e Qz2aa Qz2af Qz1d1 Qz1c0 Qz1bd Qz9c Qz2a6 Qz1480 Qz1481 Qz2b3 Qz1482 Qz1678 Qz2b5 Qz4001.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * The loops over the storage tables in update_builder_from_tx, with work that heap growth may pay *)
Section Paid.
Context {F:Type}(C:N).
Lemma at_dec (s:state 64 F)key sh e q n:mapped s ->
(forall v,eval s e=Some v ->sh=shape_of v ->paid_at C(set_var key v s)q n) ->paid_at C s(Dec key sh e q)(statement_steps(Dec key sh e q)+n).
Proof.
intros M Q r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(statement_steps(Dec key sh e q)+j+owed C o z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma at_seq (s:state 64 F)p q a b:paid_at C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->paid_at C u q b) ->paid_at C s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z) u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
destruct(Q u eq_refl (Y eq_refl) _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma at_mono (s:state 64 F)p a b:paid_at C s p a ->a<=b ->paid_at C s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(X & Y);split;[lia|exact Y]. Qed.
Definition leaf(p:prog 64):bool:=match p with Assign Local _ _|panLang.Return _|panLang.Skip=>true|_=>false end.
Lemma leaf_paid root(start:state 64 F)p:leaf p=true ->returns_paid C root start p(statement_steps p).
Proof.
intro L;apply paid_flat;[destruct p;try discriminate L;[reflexivity|destruct v;[reflexivity|discriminate L]|reflexivity]|].
intros s r t k _ _ _ _ W;rewrite source_work_unfold in W;destruct p;try discriminate L;cbn [work_layer] in W;injection W as <-;lia.
Qed.
Lemma leaf_at (s:state 64 F)p:leaf p=true ->mapped s ->has_heap s ->paid_at C s p(statement_steps p).
Proof. intros L M H;exact(leaf_paid p s p L s(reached_root p s)M H). Qed.
(** A loop with a counter. *)
Lemma count_rounds root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->
returns_paid C root start body price ->reached root start(While(table_guard i upper)body)s ->mapped s ->has_heap s ->
has_word s i(n2w 0) ->has_word s upper bound ->
paid_at C s(While(table_guard i upper)body)(statement_steps(While(table_guard i upper)body)+(statement_steps(While(table_guard i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,has_word st i v /\has_word st upper bound /\n=signed_index bound-signed_index v).
eapply at_mono;[|apply N.add_le_mono_l,N.mul_le_mono_l,(signed_scan_distance_zero bound)].
refine(paid_rounds C root start(table_guard i upper)body inv price Pay _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx & Idx & Held0 & ->)Test NZ Fuel Run OK.
pose proof(table_guard_order _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(nested_stride_sound _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(nested_stride_sound _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:signed_index(idx+n2w 1)%w=signed_index idx+1).
{ apply(signed_index_step _ 1(signed_index bound));[exact Lt|].
assert(signed_index bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(signed_index bound-signed_index(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
(** ** One inner table *)
Definition inner_cost e c:N:=statement_steps builder_storage_scan+(statement_steps(Dec(strlit "j")One(panLang.Const(n2w 0))storage_scan_loop)+
(statement_steps storage_scan_loop+(statement_steps storage_scan_loop+e)*c)).
Lemma inner_paid root(start s:state 64 F)e tab c:returns_paid C root start storage_scan_body e ->reached root start builder_storage_scan s ->mapped s ->has_heap s ->
has_word s(strlit "inner")tab ->leaf_table_slot s tab 24 c ->paid_at C s builder_storage_scan(inner_cost e(w2n c)).
Proof.
intros Pay Re M H Tab Cell;unfold inner_cost;rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(read_table_count _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn [eval] in Z;injection Z as <-.
refine(count_rounds root start _(strlit "j")(strlit "icap")storage_scan_body e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay R2 M H _ _).
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
(** ** One entry of the outer table *)
Definition item_price:N:=Eval vm_compute in match normal_lookup merge_prices(strlit "htab_item")with Some n=>n|None=>0 end.
Lemma item_checked:normal_lookup merge_prices(strlit "htab_item")=Some item_price.
Proof. vm_compute;reflexivity. Qed.
Definition item_floor(d:option(list(varname*shape)*(prog 64*shape))):bool:=match d with Some(_,(b,_))=>floor_ok b|None=>false end.
Lemma item_floor_checked:item_floor(FLOOKUP guest_table(strlit "htab_item"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma item_paid root(start:state 64 F):forall ps body rt,FLOOKUP guest_table(strlit "htab_item")=Some(ps,(body,rt)) ->returns_paid C root start body item_price.
Proof.
intros ps body rt D;pose proof item_floor_checked as Ok;rewrite D in Ok;cbn in Ok.
apply paid_flat;[exact Ok|apply everywhere_reached;exact(merge_prices_sound _ _ _ _ _ D item_checked)].
Qed.
End Paid.
End Qz4081.

Module Qz4082.
Import Qz36e3 Qz1a23 Qz150d Qz1459 Qz30c.
Import Qz3708 Qz356a Qz3569.
Import Qz36e5.
Import Qz3707 Qz1a37.
Import Qz2b8e.
Import Qz3709 Qz2bc3 Qz2bc2 Qze0d Qz1e2 Qz2ef.
Import Qz3706 Qz3556.
Import Qz3306 Qz18ca Qz15af Qz18e9.
Import Qz370a Qz21cc Qza1.
Import Qz1e Qz370b Qz3764 Qz36d5 Qza14 Qz1864 Qz1518.
Import Qz2bae Qz3744 Qz3746 Qz3745 Qz3705.
Import Qz3722 Qz3742.
Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import Qz370d.






Import Qz1cd1 Qz257.
Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qzc42 Qz14d4 Qz1508 Qz14eb Qz1507 Qz1509 Qz2b82 Qz2b81 Qz3703.







Import Qz2be Qz172a Qz1210 Qz9f8 Qz130e Qz2bb2 Qz2e75 Qz33bd Qz33c3 Qz3357 Qz3354 Qz19c5.
Import Qz370f Qz33c2.
Import Qz1661.
Import Qz1935.
Import Qz3393 Qz2ba5 Qz3307 Qz1cd5 Qz30e3 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1665 Qz1662.
Import Qz33be Qz33bf Qz3353 Qz3173 Qz1a3e Qz19cd Qz1a3c Qz19e8 Qz13fc Qz1a4b Qz769.
Import Qz2ada Qz118b.
Import Qz33c0 Qz33c1 Qz1a57 Qz1a40 Qza0c Qz1a4a Qz145a.

Import Qz3704 Qz3712 Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qzd80 Qz26ad Qz2713 Qz26a9 Qz13fa Qzd77 Qz2ab5 Qz2689 Qz1480 Qzd7d Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qze13 Qz19b9 Qz7ca Qz3175 Qz2bbe Qz33bb Qz3396 Qzf20 Qz15 Qza01 Qz1a28 Qz26d5 Qz2135 Qz26d2 Qz1847.
Import Qz3162 Qz3167 Qz1a39 Qz84d Qzd7b Qzf0f Qza12 Qz848 Qzd81 Qzb Qz1a0.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz26ac Qz8a6.
Import Qzf Qzd Qz1dd Qz1d0 Qz256 Qz255 Qz3c6 Qz342 Qz7a8 Qz7b1 Qz7b0 Qzc7 Qz136 Qz1e3.
Import Qza0 Qz7b2.
Import Qz9c9.
Import Qz1513 Qz30f0.
Import Qz36e3 Qz1a23 Qz150d Qz1459 Qz30c.
Import Qz3708 Qz356a Qz3569.
Import Qz36e5.
Import Qz3707 Qz1a37.
Import Qz2b8e.
Import Qz3709 Qz2bc3 Qz2bc2 Qze0d Qz1e2 Qz2ef.
Import Qz3706 Qz3556.
Import Qz3306 Qz18ca Qz96 Qz15af Qz18e9.
Import Qz370a Qz21cc Qza1.
Import Qz1e Qz370b Qz3764 Qz36d5 Qza14 Qz1864 Qz1518.
Import Qz2bae Qz3744 Qz3746 Qz3745 Qz3705 Qz3169 Qz317b.
Import Qz3722 Qz3742.
Import Qz370e Qz3710 Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qzd80 Qz1cd5 Qz26ad Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz10fa Qz10f9 Qz1149 Qz342 Qz248 Qz19a8 Qz351 Qz19a7.
Import extra.
Import Qz370f.
Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz3162 Qz2ada.
Import Qz33c0 Qz33c1 Qza0c Qz145a.
Import Qz3704.
Import Qz370c Qz370d.
Import Qz1cd1 Qz33bc.
Import Qz1514.
Import Qz14d4 Qzf0f.
Import Qz2baf Qz2b81 Qz1765 Qz2a98 Qz14ff Qz1509 Qzc46.

Import Qz19fb Qzc42 Qz2b82 Qz1508 Qz1507 Qz3703.
Import Qz2bb0 Qz32f8 Qz18c9 Qz1767.
Import Qz3711 Qz3712 Qz3713 Qz1a6f.
Import Qz33b4 Qz265b.
Import Qz33b6 Qz33b9 Qz33ba.
Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz1a39 Qz84d Qzd7b Qz848.
Import Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f.
Import Qz3721.
Import Qz26ac Qz8a6.
Import Qz37dd Qz37c8 Qz37db Qz21cc Qz3173.
Import Qz3478 Qz1686 Qz157b Qz257 Qz459 Qz7ad Qz1dd Qz1e3.
Import Qza0.
Import Qz18be Qz176e Qz1568 Qz1566 Qz1a0.
Import Qzdff Qz14f9 Qz18ba Qzd81 Qza12 Qz18bf Qz13fc.
Import Qz1773 Qz1770 Qz14eb Qz18c0.
Import Qz19f9 Qz19cd Qz1661 Qz1665.
Import Qz17b6.
Import Qz1513 Qz30f0 Qz3765 Qz37e4 Qz37df Qz3b79 Qz3b8c.
Import Qz3399 Qz3167 Qz3720 Qz3393 Qz37e3 Qzf20 Qz3b8d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
(** * The table directory after the loop over the accounts.
    The incorporation need not return: only this loop has to end. *)
Import Qz26d5 Qz2135 Qz26d2 Qz147f Qz1480 Qz3fc5.
(** builder_directory, with the arrays of the inner tables among the regions that the tables of the block and of the transaction avoid. *)
Theorem builder_directory_apart packet input ctxt s0 fuel (sys en b first_head z:S) bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first_head ->state_frame first_head=state_frame b ->
evaluate(While outer_guard account_scan_body,first_head)=(None,z) ->lower<=clock z ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell) ->
(forall out,reached Qz15.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
packet_scan_entry packet sys out en b bs pl rows n bo arr) ->
entry_cache start en bs arr ->
reached builder_incorporation_call b storage_outer_tail z ->
exists tx msg fence first h0 outer sources,storage_iterator_directory z tx h0 outer sources /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\forall p k,storage_iterator_segments sources p k ->owns p k) /\
forall inner,reached storage_outer_tail z builder_storage_scan inner ->lower<=clock inner ->
(exists X,storage_iterator_rows inner h0 sources X) /\storage_outer_snapshot z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n sponge_frontier)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(incorporation_after_output start en (proj1 M) R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(entry_scan_seed start en ws bs arr ltac:(lia) ltac:(lia) ltac:(lia) Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:heap_ptr_at b hp)by(change(heap_ptr_at(state_frame b)hp);rewrite Frame;exact PtE).
assert(WC:witness_storage_cache b hp ws item)by(change(witness_storage_cache(state_frame b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(path_clock_bound _ _ _ _ ToEn);pose proof(path_clock_bound _ _ _ _ Build);pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(transaction_setup_tables start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key setup_keys ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(setup_key_frame _ _ _ Code Route key J).
exact(setup_key_frame _ _ _ Code (reached_trans _ _ _ _ _ _ Route ToEn) key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _ (or_introl eq_refl)).
change(FLOOKUP(globals(state_frame en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(prior_directory_frame sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) DirKeep)
as(KeyDir & DirFrame).
destruct(transaction_setup_order start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)builder_key=Some(ValWord buf)).
{ rewrite(Keys _ (or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)builder_key=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf (Limit hcat Hcat)).
pose proof(scan_storage_origin sys b hcat Hcat (StRow hcat Hcat)
(Keys _ (or_intror(or_intror(or_introl eq_refl)))) Header)as Origin.
assert(IndexLow:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->segment_apart c l p k)by(intros c l []).
pose proof(restore_scan_registry sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:storage_key_order bs tx)by(unfold storage_key_order;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:iterator_publication tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(publish_history_iterator tailfin en bs tx msg fence first _ packet (w2n stop-w2n packet)
RunTabs (or_intror(conj eq_refl eq_refl)) Size FitPacket ltac:(lia) SameD SameB Words0 Keys0). }
assert(Bands:forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:segment_apart bs (w2n buf+64-w2n bs) p k).
{ refine(Move v prev w q OldCache Live bs (w2n buf+64-w2n bs) ltac:(lia) ltac:(lia) ltac:(lia) _ p k Seg).
intros a l J;destruct(Buffer a l J);unfold segment_apart;lia. }
unfold segment_apart in Gap;lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(scan_storage_protected sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet) msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold heap_ptr_at in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:heap_ptr_at en top).
{ change(heap_ptr_at(state_frame en)top);rewrite <-Frame;exact Htop. }
destruct(scan_directory_transport sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(builder_pair_from_origins sys b
(builder_index_origin_trans sys en b AcOrigin (builder_index_origin_frame en b Frame)) Origin Pair0)as Pair.
destruct(scan_entry_layout sys en b dir tx top accIndex v prev Frame Htop IName IReady (Transfer _ PrevReads) OldCache (fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->history_reads_within b dir (away_from c l))by(intros c l []).
assert(Limit0:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0 []. }
pose (Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold heap_ptr_at in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:live_cache en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(live_cache_same en b w0 i0 Live (f_equal(@memory_globals _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold heap_ptr_at in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:live_cache b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(history_select_seed item (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k []).
pose proof(set_seed_earlier sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub (proj1(Bands ws item LiveEntry)) ltac:(lia) ltac:(lia) ltac:(lia) TxPacket
(proj1 Cache) Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
assert(Words:forall a,system_early_catalog_cells pl bo a ->index_scan_word region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n sponge_frontier)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(registry_rows_at_builder sys b bs tx arr _ Inner Registry ltac:(lia) Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia) PL BO ltac:(lia) Msg Init KB Nib L ltac:(lia) ltac:(lia) Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia) Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia) Words (fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qz4082.

Module Qz4083.
(** * Disjoint blocks in one heap: the sum of their sizes *)
Import NArith List Lia Bool.
Import ListNotations.
Open Scope N_scope.
Definition total(l:list(N*N)):N:=fold_right(fun x a=>snd x+a)0 l.
Definition beside(x y:N*N):Prop:=fst x+snd x<=fst y \/fst y+snd y<=fst x.
Lemma total_partition f l:total l=total(List.filter f l)+total(List.filter(fun x=>negb(f x))l).
Proof. induction l as[|x l IH];[reflexivity|]. cbn[List.filter];destruct(f x);cbn[negb total fold_right]in *;unfold total in *;lia. Qed.
Lemma filter_pairs(R:N*N->N*N->Prop)f l:List.ForallOrdPairs R l ->List.ForallOrdPairs R(List.filter f l).
Proof.
induction 1 as[|x l H P IH];[constructor|cbn[List.filter];destruct(f x);[constructor;[|exact IH]|exact IH]].
rewrite List.Forall_forall in H|-*;intros y I;apply List.filter_In in I as(I & _);exact(H y I).
Qed.
Theorem disjoint_total:forall k l lo hi,(length l<=k)%nat ->lo<=hi ->List.ForallOrdPairs beside l ->
(forall x,List.In x l ->0<snd x /\lo<=fst x /\fst x+snd x<=hi) ->total l<=hi-lo.
Proof.
induction k as[|k IH];intros[|(b & n)l]lo hi Len Order Pairs Inside;try(cbn;lia);[cbn in Len;lia|].
inversion Pairs as[|? ? Head Rest];subst.
destruct(Inside(b,n)(or_introl eq_refl))as(P0 & P1 & P2);cbn[fst snd]in P0,P1,P2.
rewrite List.Forall_forall in Head.
set(f:=fun x:N*N=>fst x+snd x<=?b).
assert(A:total(List.filter f l)<=b-lo).
{ apply IH;[pose proof(List.filter_length_le f l);cbn in Len;lia|lia|exact(filter_pairs _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I & F);unfold f in F;apply N.leb_le in F.
destruct(Inside x(or_intror I))as(Q0 & Q1 & Q2);auto. }
assert(B:total(List.filter(fun x=>negb(f x))l)<=hi-(b+n)).
{ apply IH;[pose proof(List.filter_length_le(fun x=>negb(f x))l);cbn in Len;lia|lia|exact(filter_pairs _ _ _ Rest)|].
intros x I;apply List.filter_In in I as(I & F);unfold f in F;apply negb_true_iff,N.leb_gt in F.
destruct(Inside x(or_intror I))as(Q0 & Q1 & Q2);destruct(Head x I)as[Q|Q];cbn[fst snd]in Q;[auto|lia]. }
change(n+total l<=hi-lo);rewrite(total_partition f l);lia.
Qed.
End Qz4083.

Module Qz4084.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz1db Qz250 Qz1d1 Qz4b6 Qz30f.
Import words alignment.
Import SourceSemantics.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz250 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Import finite_map.
Import panLang.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import SourceSemantics.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz3b79 Qzffd Qz86f Qzde2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Import HostMemory.
Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.
Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1855 Qz2ab Qz250 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37db Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c Qz3b8d.
Import Qz37e3.
Import Qz147f Qz1480 Qz1481 Qz1482 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz4082 Qz3fc7 Qz3fbb.
Open Scope N_scope.
Import Qz2ab8 Qz81e Qza0c Qz1a0 Qz1c0 Qz1bd Qz5bd Qza0d Qza0f Qz4083 Qz3f6e Qz3fc8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(** * The outer table and one inner table share the heap *)
(** The four blocks of a table that is ready. *)
Definition blocks(r:table_instance):list(N*N):=let a:=table_arrays_at r in
[(w2n(table_address r),88);(w2n(array_keys a),(array_capacity a+1)*table_stride r);(w2n(array_nodes a),(array_capacity a+1)*32);(w2n(array_order a),(array_capacity a+1)*8)].
Lemma block_segment r x:List.In x(blocks r) ->exists b n,instance_segments r b n /\x=(w2n b,n).
Proof.
unfold blocks,instance_segments,array_segments,table_segment;cbv zeta;intros[<-|[<-|[<-|[<-|[]]]]];do 2 eexists;(split;[|reflexivity]);tauto.
Qed.
Lemma ready_blocks {F}(s:state 64 F)hp r:reusable_instance_ready s hp r ->
List.ForallOrdPairs beside(blocks r) /\(forall x,List.In x(blocks r) ->0<snd x /\2701131776<=fst x /\fst x+snd x<=2952790016) /\
exists c,gas_cell s(table_address r)24=panSem.Word c /\memaddrs s(table_address r+n2w 24)%w /\2*w2n c<=array_capacity(table_arrays_at r) /\table_bytes r<=table_stride r /\20<=table_bytes r.
Proof.
intros(Base & Key & Wide & Half1 & _ & _ & _ & End & pos & next & live & slots & Layout & _ & _ & Balance & (_ & Next) & _).
destruct Layout as((A1 & A2 & A3) & K1 & K2 & _ & Width & _ & _ & _ & _ & (D & Cell) & _).
change(2701131776<=w2n(table_address r))in Base;change(w2n heap_limit)with 2952790016 in A3.
unfold blocks;set(a:=table_arrays_at r)in *;cbv zeta in *;set(cap:=array_capacity a)in *.
assert(Pos:0<(cap+1)*table_stride r)by(apply N.mul_pos_pos;lia).
split;[|split].
- repeat constructor;unfold beside;cbn[fst snd];lia.
- intros x[<-|[<-|[<-|[<-|[]]]]];cbn[fst snd];lia.
- exists pos;split;[exact Cell|split;[exact D|split;[|split;[exact Width|]]]].
+ unfold pool_balance in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia].
+ clear -Key;destruct Key as[[->|[->|[-> | ->]]]| ->];lia.
Qed.
Lemma pairs_app(R:N*N->N*N->Prop)l m:List.ForallOrdPairs R l ->List.ForallOrdPairs R m ->(forall x y,List.In x l ->List.In y m ->R x y) ->List.ForallOrdPairs R(l++m).
Proof.
intros P Q J;induction P as[|x l Hx P IH];[exact Q|].
constructor;[apply List.Forall_app;split;[exact Hx|apply List.Forall_forall;intros y I;exact(J x y(or_introl eq_refl)I)]|].
apply IH;intros u y I;exact(J u y(or_intror I)).
Qed.
(** Two tables in one heap: with M entries of a key of at least 20 bytes and I entries of a key of 32 bytes. *)
Theorem joint_entries {F}(s u:state 64 F)hp h0 r q:reusable_instance_ready s hp r ->reusable_instance_ready u h0 q ->table_bytes q=32 ->
apart_from(instance_segments q)r ->
exists c d,gas_cell s(table_address r)24=panSem.Word c /\memaddrs s(table_address r+n2w 24)%w /\gas_cell u(table_address q)24=panSem.Word d /\memaddrs u(table_address q+n2w 24)%w /\
120*w2n c+144*w2n d<=251658240.
Proof.
intros R Q W Apart.
destruct(ready_blocks s hp r R)as(Pr & Ir & c & Cc & Dc & Hc & Wc & Kc).
destruct(ready_blocks u h0 q Q)as(Pq & Iq & d & Cn & Dd & Hd & Wd & Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply pairs_app;[exact Pr|exact Pq|].
intros x y I J;destruct(block_segment r x I)as(b & n & Sb & ->);destruct(block_segment q y J)as(e & m & Se & ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(disjoint_total _ _ 2701131776 2952790016 (le_n _) ltac:(clear;lia) Pairs
(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
set(cr:=array_capacity(table_arrays_at r))in *;set(cq:=array_capacity(table_arrays_at q))in *;rewrite W in Wd.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
assert(Mq:(cq+1)*32<=(cq+1)*table_stride q)by(apply N.mul_le_mono_l;exact Wd).
clear -Sum Mr Mq Hc Hd;lia.
Qed.

Lemma single_entries {F}(s:state 64 F)hp r:reusable_instance_ready s hp r ->
exists c,gas_cell s(table_address r)24=panSem.Word c /\memaddrs s(table_address r+n2w 24)%w /\w2n c<=2097152.
Proof.
intro R;destruct(ready_blocks s hp r R)as(Pr & Ir & c & Cc & Dc & Hc & Wc & Kc).
exists c;split;[exact Cc|split;[exact Dc|]].
pose proof(disjoint_total _ _ 2701131776 2952790016 (le_n _) ltac:(clear;lia) Pr Ir)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[total fold_right snd]in Sum.
set(cr:=array_capacity(table_arrays_at r))in *.
assert(Mr:(cr+1)*20<=(cr+1)*table_stride r)by(apply N.mul_le_mono_l;clear -Wc Kc;lia).
clear -Sum Mr Hc;lia.
Qed.

(** ** The state at the part of update_builder_from_tx over the storage tables *)
Definition joint_at {F}(low:N)(z:state 64 F):=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot z tx 32 out /\leaf_table_slot z out 24 c /\
w2n c<=2097152 /\
forall st,reached storage_outer_tail z builder_storage_scan st ->low<=clock st ->exists ptr d,has_word st(strlit "inner")ptr /\leaf_table_slot st ptr 24 d /\120*w2n c+144*w2n d<=251658240.
Definition joint_counts {F}(z:state 64 F):=joint_at 0 z.
Lemma joint_more {F}(c:N)(z:state 64 F):joint_at c(more_clock c z) ->joint_counts z.
Proof.
intros(tx & out & m & Ts & Slot & Cell & Le & All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|]]]].
intros st At _;exact(All(more_clock c st)(more_reached c _ _ _ _ At)(N.le_add_l c (clock st))).
Qed.
Lemma joint_from_directory (initial z:S) bs tx msg fence first owns h0 outer sources low:
mapped initial ->reached Qz15.entry_call initial storage_outer_tail z ->
runtime_tables_owning z bs tx msg fence first owns ->(forall p k,storage_iterator_segments sources p k ->owns p k) ->storage_iterator_directory z tx h0 outer sources ->
(forall st,reached storage_outer_tail z builder_storage_scan st ->low<=clock st ->(exists X,storage_iterator_rows st h0 sources X) /\storage_outer_snapshot z st tx) ->
joint_at low z.
Proof.
intros M Root Tabs Cover Dir All.
pose proof Dir as(Ts & Slot & _).
pose proof Tabs as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Rdy & _) & _).
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot z tx 32(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & Away).
destruct(single_entries z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
intros st At Late;destruct(All st At Late)as((X & Rows) & Snap).
destruct(scoped_storage_inner_table_from_outer storage_outer_tail initial z st storage_outer_scan_scope (proj1 M) Root At)
as(y & en & done_ & a & ptr0 & _ & _ & Item & _ & Ptr & _).
destruct(item_value_word en done_ _ _ ptr0 Item)as(ptr & ->).
destruct(selected_iterator_row initial z st bs tx msg fence first owns h0 outer sources ptr (proj1 M) Root At Tabs Dir Snap Ptr)as(q & I & Ad & Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:apart_from(instance_segments q)r)by(intros b n e k J Seg;exact(Away b n e k(Cover b n(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(joint_entries z st hp h0 r q Rr Rq Wd Apart)as(c1 & d & C1 & _ & Cn & Dd & Sum).
rewrite Cc in C1;injection C1 as <-;exists ptr,d;rewrite <-Ad in *.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|exact Sum]].
Qed.
End Qz4084.

Module Qz4085.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.

Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz124 Qz125 Qz116 Qz1ec Qz1f2 Qz1f4 Qz2b0 Qz2b2 Qz147e Qz2aa Qz2af Qz1d1 Qz1c0 Qz1bd Qz9c Qz2a6 Qz1480 Qz1481 Qz2b3 Qz1482 Qz1678 Qz2b5 Qz4001.
Import Qz2ef Qz4081 Qz4084.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * The price of the part of update_builder_from_tx over the storage tables, with work that heap growth may pay *)
Lemma assigned {F}(s u:state 64 F)k e o:evaluate(Assign Local k e,s)=(o,u) ->o=None ->exists v,eval s e=Some v /\u=set_var k v s.
Proof.
intros E ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Definition row_cost e c:N:=statement_steps storage_outer_body+(item_price+(1+(statement_steps storage_outer_item_if+N.max(statement_steps storage_outer_item_inner+inner_cost e c)(statement_steps(@panLang.Skip 64))+statement_steps storage_outer_advance))).
Definition outer_loop:prog 64:=While(table_guard(strlit "i")(strlit "cap"))storage_outer_body.
Definition tail_cost e m c:N:=statement_steps storage_outer_tail+(1+(statement_steps set_outer_count+(1+(statement_steps reset_outer_index+(1+((statement_steps outer_loop+(statement_steps outer_loop+row_cost e c)*m)+statement_steps builder_exit)))))).
Section Tail.
Context {F:Type}(C:N).
Lemma inner_mono e c d:c<=d ->inner_cost e c<=inner_cost e d.
Proof. intro L;unfold inner_cost;repeat apply N.add_le_mono_l;apply N.mul_le_mono_l;exact L. Qed.
Lemma row_paid root(z:state 64 F)e c:returns_paid C root z storage_scan_body e ->
(forall st,reached root z builder_storage_scan st ->exists ptr d,has_word st(strlit "inner")ptr /\leaf_table_slot st ptr 24 d /\w2n d<=c) ->
returns_paid C root z storage_outer_body(row_cost e c).
Proof.
intros Pay Counts;unfold row_cost.
assert(Scan:returns_paid C root z builder_storage_scan(inner_cost e c)).
{ intros st At M H;destruct(Counts st At)as(ptr & d & P & Slot & Le).
exact(at_mono C st _ _ _(inner_paid C root z st e ptr d Pay At M H P Slot)(inner_mono e _ _ Le)). }
rewrite storage_outer_body_shape;apply paid_bind;[intros ps body rt D;exact(item_paid C root z ps body rt D)|].
rewrite storage_outer_item_seq_shape;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite storage_outer_item_if_shape;apply paid_if;[|apply leaf_paid;reflexivity].
rewrite storage_outer_item_inner_shape;apply paid_dec;exact Scan.
Qed.
Theorem tail_paid(z:state 64 F)e tx out m c:mapped z ->has_heap z ->returns_paid C storage_outer_tail z storage_scan_body e ->
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot z tx 32 out ->leaf_table_slot z out 24 m ->
(forall st,reached storage_outer_tail z builder_storage_scan st ->exists ptr d,has_word st(strlit "inner")ptr /\leaf_table_slot st ptr 24 d /\w2n d<=c) ->
paid_at C z storage_outer_tail(tail_cost e(w2n m)c).
Proof.
intros M H Pay Ts Slot Cell Counts;pose proof(row_paid storage_outer_tail z e c Pay Counts)as Row.
assert(R0:reached storage_outer_tail z(Dec(strlit "outer")One outer_table_arg prep_storage_scan)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold tail_cost;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold outer_table_arg in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds & Gs);cbn in V;destruct(classical_dec _) in V;[|discriminate V];unfold gas_cell in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in *.
assert(Oy:has_word y(strlit "outer")out)by(unfold has_word;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:leaf_table_slot y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply leaf_at;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w & Ew & ->).
pose proof(read_table_count y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply leaf_at;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x & Ex & ->).
cbn[eval]in Ex;injection Ex as <-.
unfold outer_scan_end in R3|-*;change(While outer_guard storage_outer_body)with outer_loop in *.
apply at_seq;[|intros p Ep Hp;apply leaf_at;[reflexivity| |exact Hp]].
- refine(count_rounds C storage_outer_tail z _(strlit "i")(strlit "cap")storage_outer_body _ m
(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _ (reached_root(Seq outer_loop builder_exit)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Tail.

Definition joint_product:N:=916259689813.
Lemma joint_bound m c:120*m+144*c<=251658240 ->m*c<=joint_product.
Proof.
intro J;unfold joint_product.
assert(Sq:forall a b,4*(a*b)<=(a+b)*(a+b)).
{ intros a b;destruct(N.le_ge_cases a b)as[L|L];[replace b with(a+(b-a))by lia;generalize(b-a)|replace a with(b+(a-b))by lia;generalize(a-b)];intro d;ring_simplify;nia. }
pose proof(Sq(120*m)(144*c))as A;pose proof(N.mul_le_mono _ _ _ _ J J)as B.
replace(4*(120*m*(144*c)))with(69120*(m*c))in A by ring.
pose proof(N.le_trans _ _ _ A B)as D;clear -D;change(251658240*251658240)with 63331869759897600 in D;lia.
Qed.
(** The price with the shared heap: every round of the inner loops is one of at most joint_product. *)
Definition row_fixed:N:=statement_steps storage_outer_body+(item_price+(1+(statement_steps storage_outer_item_if+(statement_steps storage_outer_item_inner+inner_cost 0 0+statement_steps(@panLang.Skip 64))+statement_steps storage_outer_advance))).
Definition tail_joint e:N:=tail_cost 0 0 0+(statement_steps outer_loop+row_fixed)*2097152+(statement_steps storage_scan_loop+e)*joint_product.
Lemma tail_joint_cost e m c:m<=2097152 ->120*m+144*c<=251658240 ->tail_cost e m c<=tail_joint e.
Proof.
intros L J;pose proof(joint_bound m c J)as Pr.
assert(Row:row_cost e c<=row_fixed+(statement_steps storage_scan_loop+e)*c).
{ unfold row_cost,row_fixed,inner_cost;match goal with |- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in * end;
generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(statement_steps outer_loop+row_cost e c)*m).
{ unfold tail_cost;generalize(statement_steps outer_loop+row_cost e c)(statement_steps outer_loop+row_cost 0 0);intros;lia. }
rewrite A;unfold tail_joint.
clear A;revert Row;generalize(tail_cost 0 0 0)(row_cost e c)row_fixed(statement_steps storage_scan_loop+e);intros base row fixed w Row.
generalize(statement_steps outer_loop);intro o.
transitivity(base+(o+(fixed+w*c))*m).
- apply N.add_le_mono_l,N.mul_le_mono_r;lia.
- assert(X:(o+fixed)*m<=(o+fixed)*2097152)by(apply N.mul_le_mono_l;exact L).
assert(Y:w*(m*c)<=w*joint_product)by(apply N.mul_le_mono_l;exact Pr).
clear -X Y;replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Theorem tail_joint_paid {F}(C:N)(z:state 64 F)e:mapped z ->has_heap z ->joint_counts z ->returns_paid C storage_outer_tail z storage_scan_body e ->
paid_at C z storage_outer_tail(tail_joint e).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)Pay.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(at_mono C z _ _ _(tail_paid C z e tx out m c M H Pay Ts Slot Cell _)(tail_joint_cost e(w2n m)c Le J)).
intros st At;destruct(All st At(N.le_0_l _))as(ptr & d & P & Sd & Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia.
Qed.
End Qz4085.

Module Qz4086.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf.
Import Qz29c Qz8e Qz1d0 Qz1b4e Qzfc.
Import Qz3f75 Qz3f76 Qz3fa7 Qz3f70 Qz116 Qz127.
Import Qz1c Qz3fa8 Qz3fa9 Qz3fcc.
Import Qz3fd1.
Import Qzc Qzf6 Qz1e Qz3fd2 Qz3fd3 Qz3fd4.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

(** * A loop over the elements of a list whose size stands in a variable
    The body begins with a test that loads at x+i*z. When the range of z is one number w, the loop is a loop over records of w bytes,
    and the price of the body may use that number. *)
Definition strided (p:prog 64):option (mlstring*mlstring*mlstring):=match p with
| Seq (If (Cmp _ (panLang.Load One (Op asm.Add [Var Local x;Panop Mul [Var Local i;Var Local z]])) _) _ _) _=>Some (x,i,z)|_=>None end.
Definition stride_quote (price:renv ->prog 64 ->option N) (l:renv) (e:exp 64) p:option N:=match e,strided p with
| Cmp _ (Var Local i) _,Some (x,i',z)=>let a:=flat (range l (Var Local z)) in let w:=fst a in
if andb (andb (name_eqb i i') (w=?snd a)) (andb (andb (framed x p) (framed z p)) (andb (0<?w) (andb (w<=?2^62) (record_cap w<?dimword 64)))) then
match framed_stride i p,price [(z,a)] p with Some 1,Some n=>Some (statement_steps (While e p)+(statement_steps (While e p)+n)*(record_cap w+1))|_,_=>None end else None
| _,_=>None end.
Section Stride.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition near_at s (x:mlstring) (j:word 64) w:Prop:=exists c,has_word s x c /\byte_near (c+j*n2w w)%w.
Lemma strided_shape p x i z:strided p=Some (x,i,z) ->exists c b A B q,p=Seq (If (Cmp c (panLang.Load One (Op asm.Add [Var Local x;Panop Mul [Var Local i;Var Local z]])) b) A B) q.
Proof.
intro Q;unfold strided in Q;
repeat match type of Q with context[match ?e with _=>_ end]=>is_var e;destruct e;try discriminate Q end.
injection Q as -> -> ->;repeat eexists.
Qed.
Lemma strided_near p x i z s t j w:strided p=Some (x,i,z) ->mapped s ->has_word s i j ->(forall v,FLOOKUP (locals s) z=Some (ValWord v) ->w2n v=w) ->
evaluate(p,s)=(None,t) ->near_at s x j w.
Proof.
intros Q M I Z E;destruct(strided_shape p x i z Q) as (c0 & b & A & B & q & ->).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(If _ _ _,s)) as [[r|] u] eqn:E1;[discriminate E|].
rewrite evaluate_eqn in E1;cbn [evaluate_body] in E1.
destruct(eval s (panLang.Load One (Op asm.Add [Var Local x;Panop Mul [Var Local i;Var Local z]]))) as [v|] eqn:V.
2:{ cbn [eval] in E1,V;rewrite V in E1;discriminate E1. }
clear E E1;cbn [eval extra.OPT_MMAP] in V;unfold has_word in I;rewrite I in V;unfold near_at,has_word.
destruct(FLOOKUP (locals s) x) as [[[c]|?|? ?]|] eqn:Xw;destruct(FLOOKUP (locals s) z) as [[[d]|?|? ?]|] eqn:Zw;cbn in V;try discriminate V.
exists c;split;[reflexivity|].
replace(n2w w:word 64) with d by (rewrite <-(Z d eq_refl);symmetry;apply n2w_w2n).
set(qq:=(c+j*d)%w).
assert(Y:ordinaryDomain qq);[|exact(cell_near _ Y)].
rewrite ?(proj1 WORD_ADD_0),?n2w_w2n in V;rewrite (proj2 M) in V;unfold mem_load in V;cbn [mem_load_f] in V.
match type of V with context[classical_dec ?D]=>destruct(classical_dec D) as [Y|];[|discriminate V] end.
first[exact Y|unfold qq;revert Y;rewrite <-?word_mul_n2w,?n2w_w2n;exact(fun y=>y)].
Qed.
Theorem stride_loop c e p x i z a price (s:state 64 F):let g:=Cmp c (Var Local i) e in let w:=fst a in
strided p=Some (x,i,z) ->framed x p=true ->framed z p=true ->framed_stride i p=Some 1 ->fst a=snd a ->0<w ->w<=2^62 ->record_cap w<dimword 64 ->
(forall st,mapped st ->knows st [(z,a)] ->forall r t k,evaluate(p,st)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p st=Some k ->k<=price) ->
mapped s ->(forall v,FLOOKUP (locals s) z=Some (ValWord v) ->w2n v=w) ->
forall r t n,evaluate(While g p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (While g p) s=Some n ->
n<=statement_steps (While g p)+(statement_steps (While g p)+price)*(record_cap w+1).
Proof.
intros g w Sd Fixed Fz Step One_ Pos Small Cap Pay M Zv r t n E Nt W.
assert(Q:(exists j,has_word s i j) \/eval s g=None).
{ unfold has_word,g;cbn [eval];destruct(FLOOKUP (locals s) i) as [[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as [(j0 & I0)|Q].
2:{ rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W;rewrite Q in W;injection W as <-;lia. }
set(near:=fun j:N=>near_at s x (j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<record_cap w).
{ intros m All;destruct(All 0 ltac:(lia)) as (b & A & _).
refine(record_room (b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J) as (b' & A' & N);unfold has_word in A,A';rewrite A in A';injection A' as <-.
replace(b+j0*n2w w+n2w (j*w))%w with (b+(j0+n2w j)*n2w w)%w;[exact N|exact(record_address b j0 j w)]. }
set(inv:=fun (st:state 64 F) (m:N)=>exists v,has_word st i (j0+n2w v)%w /\v<=record_cap w /\(forall j,j<v ->near j) /\mapped st /\
(FLOOKUP (locals st) x=FLOOKUP (locals s) x /\FLOOKUP (locals st) z=FLOOKUP (locals s) z) /\m=record_cap w+1-v).
refine (ranked_fine_work statement_steps g p inv price _ (record_cap w+1) s r t _ E Nt n W).
2:{ exists 0;split;[rewrite (proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[split;reflexivity|lia]]]]]. }
intros st m y res u (v & Idx & Le & Done & Map & (Dt & Dz) & ->) Test NZ Fuel Run OK.
assert(Zs:forall v0,FLOOKUP (locals (dec_clock st)) z=Some (ValWord v0) ->w2n v0=w) by (intros v0 H;apply Zv;rewrite <-Dz;exact H).
split.
{ intros k0 K0;refine(Pay (dec_clock st) Map _ _ _ _ Run OK K0);intros y0 b0 u0 A H;cbn [rassoc] in A.
destruct(name_eqb_spec y0 z) as [->|_];[injection A as <-|discriminate A].
destruct u0 as [[v0]|?|? ?];try exact I;unfold ranged;apply inside_of;rewrite (Zs v0 H);unfold w in *;lia. }
pose proof(framed_stride_sound _ _ _ Step (dec_clock st) _ Idx) as Next;rewrite Run in Next.
destruct res as [res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(strided_near p x i z (dec_clock st) u _ w Sd Map Idx Zs Run) as (b & Hb & N);exists b;split;[unfold has_word in *;rewrite <-Dt;exact Hb|exact N]. }
assert(Lt:v<record_cap w) by (apply Enough;intros j J;destruct(N.eq_dec j v) as [->|D];[exact Rv|apply Done;lia]).
exists(record_cap w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite record_next;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v) as [->|D];[exact Rv|apply Done;lia]|]].
split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[|reflexivity]].
split;[rewrite <-Dt;exact(framed_sound _ _ Fixed (dec_clock st) u None Run ltac:(cbn;auto))|rewrite <-Dz;exact(framed_sound _ _ Fz (dec_clock st) u None Run ltac:(cbn;auto))].
Qed.
End Stride.
Definition stride_loops (L:list text) m T n (l:renv) e q:option N:=lower (stride_quote (fun l0 b=>option_map rc (cost (known m T) (all_loops L m T n) n b l0)) l e q) (all_loops L m T n l e q).
Lemma stride_loops_ok F L n m T:texts_ok F L ->@normal_env F (normal_lookup m) ->List.Forall (row_fine F) T ->cost_loops (stride_loops L m T n) F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold stride_loops,lower in Q.
pose proof(all_loops_ok F L n m T Ls Env All) as Old.
assert(Sq:forall c0,stride_quote (fun l0 b=>option_map rc (cost (known m T) (all_loops L m T n) n b l0)) l e q=Some c0 ->k<=c0).
{ intros c0 Q0;unfold stride_quote in Q0;destruct e as [ | | | | | | | | | | |f a y| | | |];try discriminate Q0;destruct a as [ |[] i| | | | | | | | | | | | | |];try discriminate Q0.
destruct(strided q) as [[[x i'] z]|] eqn:Sd;[|discriminate Q0];cbv zeta in Q0.
set(a:=flat (range l (Var Local z))) in *;destruct(andb _ _) eqn:Ok in Q0;[|discriminate Q0].
apply andb_true_iff in Ok as [O1 O2];apply andb_true_iff in O1 as [Ni Ew];apply andb_true_iff in O2 as [O3 O4];apply andb_true_iff in O3 as [Fx Fz];apply andb_true_iff in O4 as [P0 O5];apply andb_true_iff in O5 as [P1 P2].
apply N.ltb_lt in P0,P2;apply N.leb_le in P1;apply N.eqb_eq in Ew;destruct(name_eqb_spec i i') as [<-|];[|discriminate Ni].
destruct(framed_stride i q) as [[|[]]|] eqn:St;try discriminate Q0;destruct(cost _ _ _ _ _) as [o|] eqn:B in Q0;[|discriminate Q0];cbn [option_map] in Q0;injection Q0 as <-.
refine(stride_loop f y q x i z a (rc o) s Sd Fx Fz St Ew P0 P1 P2 _ M _ r t k E Nt W).
- intros st Mt Kt r0 t0 k0 E0 N0 W0;exact(proj1 (cost_sound _ _ n q st _ o (known_ok F m T Env All) Old Mt Kt B r0 t0 k0 E0 N0 W0)).
- intros v H;pose proof(range_sound s l K (Var Local z) (ValWord v) H) as R;unfold ranged in R;apply flat_inside in R;fold a in R;lia. }
destruct(stride_quote _ l e q) as [a|];destruct(all_loops L m T n l e q) as [b|] eqn:R;try discriminate Q;injection Q as <-.
- apply N.min_glb;[exact(Sq a eq_refl)|exact(Old l e q b R s r t k K M E Nt W)].
- exact(Sq a eq_refl).
- exact(Old l e q b R s r t k K M E Nt W).
Qed.
(** * The plan with this loop price too *)
Definition stride_price (L:list text) (a:state2) n p l:=cost (known (fst a) (snd a)) (stride_loops L (fst a) (snd a) n) n p l.
Definition take_stride (L:list text) (a:state2) (x:step):state2:=match x with
| Sink n f=>match FLOOKUP guest_table (strlit f) with None=>a|Some(ps,(p,_))=>match stride_price L a n p [] with None=>a
| Some o=>match normal_lookup (fst a) (strlit f) with Some old=>if rc o<?old then (fst a |+ (strlit f,rc o),snd a) else a|None=>(fst a |+ (strlit f,rc o),snd a) end end end
| Row n f args=>match FLOOKUP guest_table (strlit f) with None=>a|Some(ps,(p,_))=>match stride_price L a n p (List.combine (List.map fst ps) args) with None=>a
| Some o=>if andb (distinct (List.map fst ps)) (Nat.eqb (List.length ps) (List.length args)) then (fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a) else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma stride_good a x:good F a ->good F (take_stride L a x).
Proof.
intros [Env All];destruct x as [n f|n f args];cbn [take_stride];destruct(FLOOKUP guest_table (strlit f)) as [[ps [p sh]]|] eqn:D;try(split;assumption);
destruct(stride_price _ _ _ _ _) as [o|] eqn:B;try(split;assumption).
- assert(P:@normal_env F (normal_lookup (fst a |+ (strlit f,rc o)))).
{ refine(put_body_bound (fst a) (strlit f) ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1 (cost_sound (known (fst a) (snd a)) _ n p s [] o (known_ok F (fst a) (snd a) Env All) (stride_loops_ok F L n (fst a) (snd a) Ls Env All) M (knows_none F s) B r t k E Nt W)). }
destruct(normal_lookup (fst a) (strlit f)) as [old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _) eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as [Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn [fst snd] in D',V;rewrite D in D';injection D' as <- <- <-.
assert(Kn:knows s (List.combine (List.map fst ps) args)) by (apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound (known (fst a) (snd a)) _ n p s _ o (known_ok F (fst a) (snd a) Env All) (stride_loops_ok F L n (fst a) (snd a) Ls Env All) M Kn B r t k E Nt W) as [Lk Out].
cbn [fst snd];split;[exact Lk|intros v ->;destruct Out as (b & -> & Ra);exact Ra].
Qed.
Theorem stride_plan_good xs a:good F a ->good F (List.fold_left (take_stride L) xs a).
Proof. revert a;induction xs as [|x xs IH];intros a G;[exact G|exact(IH _ (stride_good a x G))]. Qed.
End Sound.
End Qz4086.

Module Qz4087.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf6 Qz6f Qzf Qzd Qzb Qz1e Qzfc Qz116.
Import Qz3f75 Qz3fa7 Qz3fcf Qz3fd0 Qz3fcc Qz3fd2 Qz3fd3 Qz3fd4 Qz3fd5 Qz3fe1 Qz3fe2 Qz3fe3 Qz4086.
Import Qz16.
Open Scope N_scope.

Import Qz1482 Qz3fd4.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Import Qzaf Qz119 Qzfc.
Import Qz124.
Import Qz125 Qzed Qz117 Qz116.
Import Qz1ec Qzad Qz104.
Import Qz1ed Qz1f2.
Import Qz1f3.
Import Qz1f4.
Import Qz2b0 Qz2b2 Qz147e Qz2aa Qz2b1 Qz2af Qz106 Qz76 Qz1d1 Qzb Qz1d5 Qz1c0 Qz1bd Qz9c Qz99.
Import Qz147f Qz212 Qz1d0 Qz2a6 Qz2ae.
Import Qz1480 Qz650.
Import Qz1481 Qz2b3.
Open Scope N_scope.
(** * One entry of the account table in update_builder_from_tx, from every mapped state
    The lists of changes are searched element by element; the size of an element is a constant at every call, so the loads bound the rounds. *)
Definition account_plan:list step:=[Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left (take_stride trial_text) account_plan (sharp_low,sharp_rows).
Definition row_price:option N:=option_map rc (cost (known (fst accounted) (snd accounted)) (stride_loops trial_text (fst accounted) (snd accounted) 60) 60 account_scan_body []).
Definition account_row_price:N:=2185711910178500.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque account_plan sharp_low sharp_rows cost known stride_loops account_scan_body.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as [n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(stride_plan_good F _ (trial_text_ok F));split;[exact low_env|exact(sharp_rows_ok F)]. Qed.
Theorem account_row_work F:@fine_budget F statement_steps account_scan_body account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _) as [o|] eqn:C;[|discriminate Q];cbn [option_map] in Q;injection Q as <-.
destruct(accounted_good F) as [Env All].
exact(proj1 (cost_sound _ _ 60%nat _ s [] o (known_ok F _ _ Env All) (stride_loops_ok F _ 60%nat _ _ (trial_text_ok F) Env All) M (knows_none F s) C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work storage_outer_tail.
(** The loop over the accounts and what follows, for any price [tail] of the part over the storage tables. *)
Definition account_region_price tail:N:=statement_steps account_scan_region+(statement_steps after_account_count+(1+(outer_scan_cost account_row_price (layout_capacity 24) account_scan_body+tail))).
Theorem account_region_at {F} root (start:state 64 F) tail:builder_counts root start ->contextual_budget (reached_ordered root start) storage_outer_tail tail ->
contextual_budget (reached_ordered root start) account_scan_region (account_region_price tail).
Proof.
intros Tables Tail;
intros s r t k [R A] M;destruct(account_count_bound _ _ Tables _ R M A) as (tab & pos & Aw & Slot & Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(read_table_count _ _ _ _ _ Aw Slot V) as ->.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn [eval] in Z;injection Z as <-.
apply (@scan_then_tail F root start _ account_scan_body storage_outer_tail pos account_row_price tail (layout_capacity 24)).
- exact (f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=statement_steps builder_program+(statement_steps builder_after_index+account_region_price tail).
Theorem builder_at {F} root (start:state 64 F) tail:builder_counts root start ->contextual_budget (reached_ordered root start) storage_outer_tail tail ->
contextual_budget (reached_ordered root start) builder_program (builder_price tail).
Proof.
intros Tables Tail s r t k [R A] M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply (reached_decl_work _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact (account_region_at _ _ tail Tables Tail _ exit_ finish h (conj AtAccount A) M).
Qed.
End Qz4087.

Module Qz4088.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz7b0 Qz7b1 Qz2ab Qz9f1 Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz3fb7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(** * Where the part of update_builder_from_tx over the storage tables starts, inside one transaction *)
Definition tail_mark (p:prog 64):bool:=match p with Dec key _ _ q=>bool_decide(key=strlit "outer") &&prep_mark q|_=>false end.
Example tail_scope:
forallb(excluded_entry tail_mark below_prep)(functions guestAst)=true /\
excludes_site tail_mark below_prep account_scan_body=true /\
True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example tail_merge_cut:
forallb(cut_entry merge_mark tail_mark below_prep)(functions guestAst)=true /\
before_cut merge_mark tail_mark below_prep tx_body=true /\
before_cut merge_mark tail_mark below_prep storage_outer_tail=false /\
guest_sites merge_mark tx_body=[system_incorporate_call;system_incorporate_call;system_incorporate_call;system_incorporate_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_incorporation_split:exists q,function_body guestFn_incorporate_tx_into_block=Seq builder_incorporation_call q /\excludes_site tail_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example tail_marked:tail_mark storage_outer_tail=true.
Proof. reflexivity. Qed.
Example tail_loop_split:exists g1 g2 g3,function_body guestFn_update_builder_from_tx=
Dec (strlit "idx") One g1 (Dec (strlit "aw") One g2 (Dec (strlit "cap") One g3 (Dec (strlit "i") One (panLang.Const(n2w 0))
(Seq (While outer_guard account_scan_body) (Dec (strlit "outer") One outer_table_arg prep_storage_scan))))).
Proof.
do 3 eexists;change(function_body guestFn_update_builder_from_tx)with builder_program;rewrite builder_entry_shape;unfold builder_after_index;
rewrite account_scan_shape;unfold after_account_count;rewrite storage_tail_shape;reflexivity.
Qed.
Example tail_site_marks:merge_mark system_incorporate_call=true /\tail_mark system_incorporate_call=false /\tail_mark builder_incorporation_call=false.
Proof. repeat split;reflexivity. Qed.
Example tail_loop_scope:excludes_site tail_mark below_prep (While outer_guard account_scan_body)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma none_code_tail {F}(p:prog 64)(s t:state 64 F):code s=guest_table ->evaluate(p,s)=(None,t) ->code t=guest_table.
Proof. intros C E;exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq p Skip) s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque storage_outer_tail prep_storage_scan account_scan_body excludes_site.
Lemma no_tail {F}(s u:state 64 F) p:code s=guest_table ->excludes_site tail_mark below_prep p=true ->reached p s storage_outer_tail u ->False.
Proof. intros C E R;pose proof(excluded_reach _ _ (proj1 tail_scope) p s _ u C E R)as Bad;rewrite tail_marked in Bad;discriminate Bad. Qed.
Example prep_unmarked:excludes_site tail_mark below_prep prep_storage_scan=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_self {F}(z st:state 64 F):code z=guest_table ->reached storage_outer_tail z storage_outer_tail st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite storage_tail_shape in R0 at 1;destruct(dec_head _ _ _ _ _ _ _ R0)as[(_ & E)|(v & V & _ & R1)];[exact E|].
exfalso;exact(no_tail (set_var(strlit "outer")v z) st prep_storage_scan C prep_unmarked R1).
Qed.
Local Ltac dec_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem tail_origin {F}(sys st:state 64 F):
code sys=guest_table ->reached tx_body sys storage_outer_tail st ->
exists inc b first z,reached tx_body sys system_incorporate_call inc /\reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\reached builder_incorporation_call b storage_outer_tail z /\st=z.
Proof.
intros C R;destruct tail_merge_cut as(Closed & Root & Bad & Only);destruct tail_site_marks as(_ & N1 & N2).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_call)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(storage_outer_tail=system_incorporate_call)in E;rewrite <-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct tail_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_tail t st q (none_code_tail _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(storage_outer_tail=builder_incorporation_call)in E;rewrite <-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_tail _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(tail_self z st (none_code_tail _ _ _ Cf Ez) In5).
Qed.
End Qz4088.

Module Qz4089.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf6 Qz6f Qzf Qzd Qzb Qz1e Qzfc Qz116.
Import Qz3f75 Qz3fa7 Qz3fcf Qz3fd0 Qz3fcc Qz3fd2 Qz3fd3 Qz3fd4 Qz3fd5 Qz3fe1 Qz3fe2 Qz3fe3 Qz4086 Qz3fe5 Qz4087.
Import Qz16.
Open Scope N_scope.

Import Qz1482 Qz3fd4.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Import Qzaf Qz119 Qzfc.
Import Qz124.
Import Qz125 Qzed Qz117 Qz116.
Import Qz1ec Qzad Qz104.
Import Qz1ed Qz1f2.
Import Qz1f3.
Import Qz1f4.
Import Qz2b0 Qz2b2 Qz147e Qz2aa Qz2b1 Qz2af Qz106 Qz76 Qz1d1 Qzb Qz1d5 Qz1c0 Qz1bd Qz9c Qz99.
Import Qz147f Qz212 Qz1d0 Qz2a6 Qz2ae.
Import Qz1480 Qz650.
Import Qz1481 Qz2b3.
Open Scope N_scope.
Import Qz298 Qz147f Qz268 Qz2e32 Qz2e33 Qz2e34 Qz3fea Qz3f8d.
(** * One entry of an inner storage table in update_builder_from_tx, for given prices [P] of the functions that depend on the tables *)
Definition change_names:list string:=["bal_ensure_account";"lst_push";"htab_item";"add_storage_write";"remove_storage_write";"get_pre_tx_account";"idx_start_account"].
Definition changed:state2:=List.fold_left (take_stride trial_text) [Sink 300 "add_storage_write";Sink 300 "remove_storage_write"] accounted.
Definition change_values:list N:=Eval vm_compute in List.map (fun f=>match normal_lookup (fst changed) (strlit f) with Some n=>n|None=>0 end) change_names.
Definition change_prices:list (mlstring*N):=List.combine (List.map strlit change_names) change_values.
Lemma change_computed:List.forallb (priced_in (normal_lookup (fst changed))) change_prices=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque accounted.
Lemma changed_good F:good F changed.
Proof. unfold changed;exact(stride_plan_good F _ (trial_text_ok F) _ _ (accounted_good F)). Qed.
Theorem change_prices_ok F:List.Forall (@priced_name F) change_prices.
Proof.
pose proof(proj1(changed_good F)) as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _) change_computed a Ia) as C;unfold priced_in in C.
destruct(normal_lookup (fst changed) (fst a)) as [n|] eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition with_changes (m:summary_map):summary_map:=List.fold_left (fun m a=>m |+ (fst a,snd a)) change_prices m.
Definition storage_map P:summary_map:=List.fold_left (reached_sink sharp_loops sharp_rows 40) (List.map strlit ["stor_lookup";"record_pre_state_read";"get_pre_tx_storage";"idx_start_storage"]) (with_changes (upper_map P)).
Definition entry_price P:option N:=option_map rc (cost (known (storage_map P) sharp_rows) sharp_loops 40 storage_scan_body []).
Local Opaque sharp_low sharp_rows sharp_loops guest_table normal_lookup.
Section Entry.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma changes_kept m:reached_env root start (normal_lookup m) ->reached_env root start (normal_lookup (with_changes m)).
Proof.
unfold with_changes;generalize (change_prices_ok F);generalize change_prices as l;intros l G;revert m;induction l as [|a l IH];intros m E;[exact E|inversion G as [|? ? Ga Gl];subst;cbn [List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply everywhere_reached;exact(Ga ps p sh D).
Qed.
Lemma storage_env P:List.Forall (given_on root start) P ->reached_env root start (normal_lookup (storage_map P)).
Proof.
intro G;unfold storage_map.
exact(reached_sinks_sound root start sharp_low sharp_loops low_env sharp_loops_ok sharp_rows 40 _ _ (sharp_rows_ok F) (changes_kept _ (upper_env root start P G))).
Qed.


End Entry.
Definition fact0 f n:mlstring*N:=(strlit f,n).
Definition entry_total:N:=8612012019493600307814.




(** With the price of the decoder at the covered starts nothing else is a premise. *)
End Qz4089.

Module Qz408a.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.

Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz4001 Qz212.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import Qz9b.
(** * memeq answers 1 when both arguments are the same pointer *)
Fixpoint alike (fuel:nat)(x y:exp 64):bool:=match fuel with O=>false|S fuel=>match x,y with
| Var Local v,Var Local w=>bool_decide(v=w) ||(bool_decide(v=strlit "a") &&bool_decide(w=strlit "b"))
| panLang.Const v,panLang.Const w=>w2n v=?w2n w
| panLang.Load One e,panLang.Load One f=>alike fuel e f
| LoadByte e,LoadByte f=>alike fuel e f
| Op asm.Add l,Op asm.Add m=>forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m) &&Nat.eqb(List.length l)(List.length m)
| _,_=>false end end.
Definition kept_name(k:varname):bool:=negb(bool_decide(k=strlit "a")) &&negb(bool_decide(k=strlit "b")).
Definition unequal(e:exp 64):bool:=match e with Cmp NotEqual x y=>alike 9 x y|_=>false end.
Fixpoint sane(p:prog 64):bool:=match p with
| Dec k _ _ q=>kept_name k &&sane q
| Seq p q=>sane p &&sane q
| If e p q=>sane q &&(unequal e ||sane p)
| While _ q=>sane q
| Assign Local k _=>kept_name k
| panLang.Return(panLang.Const w)=>w2n w=?1
| panLang.Skip=>true
| _=>false end.
Example memeq_sane:sane(function_body guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Self.
Context {F:Type}.
Definition pointers(s:state 64 F)(v:word 64):=FLOOKUP(locals s)(strlit "a")=Some(ValWord v) /\FLOOKUP(locals s)(strlit "b")=Some(ValWord v).
Lemma alike_list(s:state 64 F)fuel:(forall x y,alike fuel x y=true ->eval s x=eval s y) ->forall l m,
forallb(fun p=>alike fuel(fst p)(snd p))(List.combine l m)=true ->List.length l=List.length m ->extra.OPT_MMAP(eval s)l=extra.OPT_MMAP(eval s)m.
Proof.
intros IH;induction l as[|x l Il];intros[|y m]H L;try discriminate L;[reflexivity|].
cbn[List.combine forallb fst snd]in H;apply andb_true_iff in H as(H1 & H2);cbn[extra.OPT_MMAP];rewrite(IH _ _ H1),(Il m H2)by(now injection L);reflexivity.
Qed.
Lemma alike_eval(s:state 64 F)v:pointers s v ->forall fuel x y,alike fuel x y=true ->eval s x=eval s y.
Proof.
intros(A & B);induction fuel as[|fuel IH];intros x y H;[discriminate H|cbn[alike]in H].
destruct x;try discriminate H;destruct y;
repeat match type of H with context[match ?z with _=>_ end]=>is_var z;destruct z;try discriminate H end;try discriminate H.
- apply N.eqb_eq,w2n_11 in H as ->;reflexivity.
- apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H as ->;reflexivity|apply andb_true_iff in H as(H1 & H2)].
apply bool_decide_spec in H1;apply bool_decide_spec in H2;subst;cbn[eval];congruence.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- cbn[eval];rewrite(IH _ _ H);reflexivity.
- apply andb_true_iff in H as(H & L);apply Nat.eqb_eq in L.
cbn[eval];rewrite(alike_list s fuel IH _ _ H L);reflexivity.
Qed.
Lemma unequal_eval(s:state 64 F)v e w:pointers s v ->unequal e=true ->eval s e=Some(ValWord w) ->w=n2w 0.
Proof.
intros P U E;destruct e;try discriminate U;match goal with c:cmp|-_=>destruct c end;try discriminate U;unfold unequal in U.
cbn[eval]in E;rewrite(alike_eval s v P 9%nat _ _ U)in E.
match type of E with context[eval s ?y]=>destruct(eval s y)as[[[z]| |]|];try discriminate E end.
cbn[word_cmp]in E;rewrite(proj2(bool_decide_spec(z=z))eq_refl)in E;cbn in E;now injection E.
Qed.
Definition answered(v:word 64)(r:option(panSem.result 64))(t:state 64 F):Prop:=match r with
| None|Some panSem.Continue|Some panSem.Break=>pointers t v|Some(panSem.Return w)=>w=ValWord(n2w 1)|_=>True end.
Lemma not_same(k n:varname):negb(bool_decide(k=n))=true ->k<>n.
Proof. intros H ->;rewrite(proj2(bool_decide_spec(n=n))eq_refl)in H;discriminate H. Qed.
Lemma kept_lookup k(l:fmap varname (panSem.v 64))o n:kept_name k=true ->n=strlit "a" \/n=strlit "b" ->FLOOKUP(res_var l(k,o))n=FLOOKUP l n.
Proof.
intros K N0;unfold kept_name in K;apply andb_true_iff in K as(K1 & K2);apply not_same in K1;apply not_same in K2.
destruct o as[o|];cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E|_];try reflexivity;destruct N0;congruence.
Qed.
Theorem self_answers:forall c p(s t:state 64 F)r v,clock s<=c ->sane p=true ->pointers s v ->evaluate(p,s)=(r,t) ->answered v r t.
Proof.
induction c as[c IHc]using(well_founded_induction N.lt_wf_0).
fix IH 1;intros p s t r v Ck Ok P E;rewrite evaluate_eqn in E;destruct p;try discriminate Ok;cbn[sane]in Ok;cbn[evaluate_body]in E.
all:try(match type of E with(None,_)=_=>injection E as <- <-;exact P end).
- apply andb_true_iff in Ok as(K & Ok);destruct(eval s e)as[w|];[|injection E as <- <-;exact I].
destruct(bool_decide _);[|injection E as <- <-;exact I].
match type of E with context[evaluate(p,?u)]=>destruct(evaluate(p,u))as[o z]eqn:B end.
injection E as <- <-;apply(IH p _ _ _ v)in B;[|exact Ck|exact Ok|].
+ assert(Pz:pointers z v ->pointers(set_locals(res_var(locals z)(m,FLOOKUP(locals s)m))z)v).
{ intros(A1 & A2);split;cbn[set_locals locals];rewrite kept_lookup by(auto);assumption. }
destruct o as[[]|];cbn[answered]in*;auto.
+ destruct P as(A1 & A2);unfold kept_name in K;apply andb_true_iff in K as(K1 & K2);apply not_same in K1;apply not_same in K2.
split;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- match goal with k:varkind|-_=>destruct k;[|discriminate Ok] end.
destruct(eval s e)as[w|];[|injection E as <- <-;exact I].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|exact I].
destruct P as(A1 & A2);unfold kept_name in Ok;apply andb_true_iff in Ok as(K1 & K2);apply not_same in K1;apply not_same in K2.
split;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- apply andb_true_iff in Ok as(O1 & O2);rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o z]eqn:B;pose proof(IH p1 _ _ _ v Ck O1 P B)as X.
destruct o as[o|];[injection E as <- <-;exact X|].
exact(IH p2 _ _ _ v(N.le_trans _ _ _(evaluate_clock _ _ _ _ B)Ck)O2 X E).
- apply andb_true_iff in Ok as(O2 & O1);destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;exact I].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[exact(IH p2 _ _ _ v Ck O2 P E)|].
apply orb_true_iff in O1 as[U|O1];[|exact(IH p1 _ _ _ v Ck O1 P E)].
rewrite(proj2(bool_decide_spec _)(unequal_eval s v e w P U G))in Z;discriminate Z.
- destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;exact I].
destruct(negb _);[|injection E as <- <-;exact P].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact I|apply N.eqb_neq in Z;rewrite fix_clock_evaluate in E].
destruct(evaluate(p,dec_clock s))as[o z]eqn:B.
assert(Cd1:clock(dec_clock s)<=c)by(change(clock s-1<=c);lia).
pose proof(IH p _ _ _ v Cd1 Ok P B)as X.
pose proof(evaluate_clock _ _ _ _ B)as T;change(clock z<=clock s-1)in T.
destruct o as[[]|];try solve[injection E as <- <-;exact X];
refine(IHc(clock z)_(While e p)z t r v(N.le_refl _)Ok X E);lia.
- destruct e;try discriminate Ok;cbn[eval]in E;apply N.eqb_eq in Ok.
destruct(_<=?_)in E;injection E as <- <-;[|exact I].
cbn[answered];f_equal;f_equal;apply w2n_11;rewrite Ok;reflexivity.
Qed.
Theorem memeq_self(s t:state 64 F)v w:pointers s v ->evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return w),t) ->w=ValWord(n2w 1).
Proof. intros P E;exact(self_answers _ _ s t _ v(N.le_refl _)memeq_sane P E). Qed.
End Self.
End Qz408a.

Module Qz408b.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.

Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz4001 Qz212.
Open Scope N_scope.

Import Qz9b.
Import Qz2e9.
Import Qz408a.
Local Opaque evaluate guest_table guestAst.
(** * ws_get_storage keeps 56 bytes in every call that reaches the decoder

    ws_storage_root_of returns the empty root itself, or it has kept the account that it decoded.  In the first case memeq compares a pointer
    with itself and ws_get_storage ends there. *)
Definition code_of f p:=option_map(fun d=>fst(snd d))(FLOOKUP guest_table(strlit f))=Some p.
Local Ltac decl:=vm_compute;reflexivity.
Lemma optional_code:code_of "ws_get_account_optional"(function_body guestFn_ws_get_account_optional). Proof. decl. Qed.
Lemma alloc_code:code_of "alloc"(function_body guestFn_alloc). Proof. decl. Qed.
Lemma equal_code:code_of "memeq"(function_body guestFn_memeq). Proof. decl. Qed.
Lemma root_code:code_of "ws_storage_root_of"(function_body guestFn_ws_storage_root_of). Proof. decl. Qed.
Section Kept.
Context {F:Type}.
Lemma called_code(s:state 64 F)f args body ls rt p:mapped s ->entry_call s(strlit f)args body ls rt ->code_of f p ->body=p.
Proof.
intros M(vs & _ & L & _)D;unfold code_of in D;unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP guest_table(strlit f))as[[ps [b r]]|];[|discriminate L].
destruct(_ && _)%bool in L;[|discriminate L];cbn in D;congruence.
Qed.
Lemma seq_return p q(s t:state 64 F)v:evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
evaluate(p,s)=(Some(panSem.Return v),t) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:B;[left;exact E|right;exists u;auto].
Qed.
Lemma guard_return g e(s t:state 64 F)v:evaluate(If g(panLang.Return e)(panLang.Skip),s)=(Some(panSem.Return v),t) ->eval s e=Some v /\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[|discriminate E].
destruct(eval s e)as[x|];[|discriminate E];destruct(_<=?_)in E;[|discriminate E];injection E as <- <-;split;reflexivity.
Qed.
Lemma guard_pass g e(s u:state 64 F):evaluate(If g(panLang.Return e)(panLang.Skip),s)=(None,u) ->u=s /\eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply bool_decide_spec in Z as ->;injection E as <-;split;reflexivity.
- destruct(eval s e);[destruct(_<=?_)in E|];discriminate E.
Qed.
Lemma alloc_room(s t:state 64 F)v:mapped s ->has_heap s ->has_word s(strlit "n")(n2w 56) ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return v),t) ->room t+56<=room s /\has_heap t.
Proof.
intros M(low & H)N0 E;destruct(room_pointer low s H)as(hp & (hq & Hq & Lo & Hi) & R).
destruct(heap_alloc_return s t(n2w 56)v(proj1 M)N0 E)as(p & P & Up & Top & _ & _ & G).
rewrite Hq in P;injection P as <-;pose proof(Up Hi)as Up'.
assert(P2:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next hq(n2w 56))))by(rewrite G,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
rewrite(room_at s hq Hq Hi),(room_at t _ P2 Top);change(w2n(n2w 56:word 64))with 56 in Up'.
split;[lia|exists(w2n(heap_next hq(n2w 56)));eexists;split;[exact P2|split;[apply N.le_refl|exact Top]]].
Qed.
Definition optional_rest:=match function_body guestFn_ws_get_account_optional with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition optional_alloc:=match optional_rest with Seq _ q=>q|_=>panLang.Skip end.
Definition optional_fill:=match optional_alloc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma optional_keeps(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(function_body guestFn_ws_get_account_optional,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 1) \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & En & B & Q & G).
assert(Fb:floor_ok body=true).
{ destruct En as(vs & _ & L & _);unfold lookup_code in L;rewrite(proj1 M)in L.
assert(X:match FLOOKUP guest_table(strlit "ws_account_leaf")with Some(_,(p,_))=>floor_ok p|None=>false end=true)by decl.
destruct(FLOOKUP guest_table _)as[[ps [b r]]|];[|discriminate X];destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _ _;exact X. }
destruct(floor_room body _ z _ Fb(M:mapped(set_locals ls(dec_clock s)))H B eq_refl)as(R1 & H1).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ B M).
change(room(set_locals ls(dec_clock s)))with(room s)in R1.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u & Q1 & Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V & _);cbn[eval]in V;now injection V. }
right;destruct(guard_pass _ _ _ _ Q1)as(-> & _).
match type of Q2 with evaluate(_,?u)=_=>assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact H1;change(room z)with(room u)in R1;revert Mu Hu R1 Q2;generalize u end.
intros u Mu Hu R1 Q2;destruct(bound_return _ _ _ _ _ _ _ _ Q2)as(b2 & l2 & r2 & w & z2 & y2 & En2 & B2 & Q3 & G2).
pose proof(called_code _ _ _ _ _ _ _ Mu En2 alloc_code)as ->.
assert(Nw:has_word(set_locals l2(dec_clock u))(strlit "n")(n2w 56)).
{ destruct En2 as(vs & A & L & _);cbn[extra.OPT_MMAP eval]in A;injection A as <-;rewrite(proj1 Mu)in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & X & Y & _);injection X as <-;exact Y. }
destruct(alloc_room _ z2 w(Mu:mapped(set_locals l2(dec_clock u)))Hu Nw B2)as(R2 & H2);change(room(set_locals l2(dec_clock u)))with(room u)in R2.
assert(Mz2:mapped z2)by exact(mapped_preserved _ _ _ _ B2 Mu).
assert(Ff:floor_ok optional_fill=true)by decl.
pose proof(proj1(floor_room optional_fill _ y2 _ Ff(Mz2:mapped(set_var(strlit "a")w(set_locals(locals u)z2)))H2 Q3 eq_refl))as R3.
change(room(set_var(strlit "a")w(set_locals(locals u)z2)))with(room z2)in R3.
assert(room t=room y)by(unfold room;rewrite G;reflexivity);assert(room y=room y2)by(unfold room;rewrite G2;reflexivity);lia.
Qed.
Theorem root_keeps(s t:state 64 F)v:mapped s ->has_heap s ->evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
FLOOKUP(globals t)(strlit "empty_trie_root")=Some v \/room t+56<=room s.
Proof.
intros M H E.
match type of E with evaluate(?p,_)=_=>let q:=eval cbn in p in change p with q in E end.
destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & En & B & Q & G).
pose proof(called_code _ _ _ _ _ _ _ M En optional_code)as ->.
destruct(seq_return _ _ _ _ _ Q)as[Q1|(u & Q1 & Q2)].
{ left;destruct(guard_return _ _ _ _ _ Q1)as(V & Gy);cbn[eval]in V;rewrite G,Gy;exact V. }
destruct(guard_pass _ _ _ _ Q1)as(-> & Ne).
destruct(optional_keeps _ z rv(M:mapped(set_locals ls(dec_clock s)))H B)as[->|R].
{ exfalso;cbn[eval set_var set_locals locals]in Ne;rewrite FLOOKUP_UPDATE in Ne;destruct(decide _)as[_|X];[|exact(X eq_refl)].
cbn[word_cmp ValWord]in Ne;match type of Ne with context[bool_decide ?P]=>rewrite(proj2(bool_decide_spec P)eq_refl)in Ne end;cbn in Ne;injection Ne as X;vm_compute in X;discriminate X. }
right;change(room(set_locals ls(dec_clock s)))with(room s)in R.
rewrite evaluate_eqn in Q2;cbn[evaluate_body]in Q2;destruct(eval _ _)in Q2;[|discriminate Q2];destruct(_<=?_)in Q2;[|discriminate Q2];injection Q2 as _ <-.
assert(room t=room z)by(unfold room;rewrite G;reflexivity);lia.
Qed.
End Kept.
End Qz408b.

Module Qz408c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.

Import SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import Qz8e Qzaa.
Import Qz96 Qz1cb Qzf6 Qz6f Qzeb.
Import string.
Import mlstring.
Import Ast.
Import Qz1cb Qzf6 Qz6f Qzeb Qz1cc Qzd Qz10.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz2c5 Qz3ba Qz1e Qz6f Qzeb Qz116 Qzfc Qz16 Qzf6 Qz206 Qz1c4 Qz1e3 Qz1d0 Qz24e Qz1ae Qz2c1 Qz1d5 Qz1db Qz1e2 Qz209 Qzec.
Import Qz2b9 Qz2ba Qz3fe6 Qz1d1 Qz2c0 Qzb Qz212.
Import Qz1c Qz8b Qzaa Qz76 Qz10 Qz284 Qz3fe7.
Import Qz3f75 Qz3fa7 Qz3fcf Qz3fcc Qz3fd3 Qz3fd4 Qz3fd5 Qz3fcb Qz3fe1 Qz3fe2 Qz3fe3 Qz3fe8 Qz3fe5.
Import Qz268 Qz2e32 Qz2e33 Qz2e34.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qz3fe9 Qz4024 Qz3f73 Qz4001 Qz4022.
Open Scope N_scope.
Import Qzec Qz124 Qz4089 Qz147f Qz4025 Qz408a Qz408b.

Import Qz3fea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
(** * The price of one entry of an inner storage table, with a rate for the heap

    The witness decoder is the only large part.  A call of ws_get_storage that reaches it has kept 56 bytes before, so a rate of [C] pays 56 times
    [C] of the call. *)
Section From.
Context {F:Type}(C:N).
Definition paid_from R (s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
k+owed C r t<=b+C*R /\(resumes r=true ->has_heap t).
Lemma bind_from R key sh f args q (s:state 64 F)a b:mapped s ->has_heap s ->room s<=R ->
(forall body ls rt,entry_call s f args body ls rt ->floor_ok body=true /\
forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work statement_steps body(set_locals ls(dec_clock s))=Some k ->k<=a) ->
(forall body ls rt v z,entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->
mapped z ->has_heap z ->room z<=room s ->paid_from R(set_var key v(set_locals(locals s)z))q b) ->
paid_from R s(DecCall key sh f args q)(statement_steps(DecCall key sh f args q)+(a+b)).
Proof.
intros M H LR P Q r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:Qz1d0.entry_call s f args body ls rt) by (exists vs;auto).
destruct(P _ _ _ En)as(Fl & Bd).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(Bd _ _ _ eq_refl Good J)as X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
assert(Y:resumes o=true ->room z<=room s /\has_heap z) by exact(floor_room body _ z o Fl(M:mapped(set_locals ls(dec_clock s)))H B).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection W as <-;injection E as <- <-;split;[cbn [owed resumes];try change(room(empty_locals z))with(room z);try(pose proof(proj1(Y eq_refl)));nia|try discriminate;intros _;exact(proj2(Y eq_refl))]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q body ls rt v z En B ltac:(congruence) ltac:(congruence) Mz (proj2(Y eq_refl)) (proj1(Y eq_refl)) o2 y h Qe) as (X2 & Y2);
[injection E as <- _;exact good|exact Hw|] end.
injection E as <- <-;injection W as <-;split;[lazymatch goal with |-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y) end;nia|exact Y2].
Qed.
Lemma kept_from R (s:state 64 F)p n b c:mapped s ->has_heap s ->floor_ok p=true ->room s+c<=R ->
(forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->k<=n) ->n<=b+c*C ->paid_from R s p b.
Proof.
intros M H Fl LR P Le r t k E good W;pose proof(P r t k E good W)as X.
split;[|intro G;exact(proj2(floor_room p s t r Fl M H E G))].
unfold owed;destruct(resumes r)eqn:G;[pose proof(proj1(floor_room p s t r Fl M H E G));nia|nia].
Qed.
Lemma leave_from R (s:state 64 F)g e q w v:has_heap s ->room s<=R ->eval s g=Some(ValWord w) ->w<>n2w 0 ->eval s e=Some v ->size_of_sh_with_ctxt(structs s)(shape_of v)<=?32=true ->
paid_from R s(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)(statement_steps(Seq(If g(panLang.Return e)(@panLang.Skip 64))q)+(statement_steps(If g(panLang.Return e)(@panLang.Skip 64))+statement_steps(panLang.Return e:prog 64))).
Proof.
intros H LR G Nz Ev Sz r t k E _ W.
assert(B:evaluate(If g(panLang.Return e)(@panLang.Skip 64),s)=(Some(panSem.Return v),empty_locals s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbv beta iota delta[ValWord];match goal with |-context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|cbn[negb];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Ev,Sz;reflexivity]. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,B in E;injection E as <- <-.
rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite B,G in W;cbv beta iota delta[ValWord]in W;match type of W with context[negb ?b]=>destruct b eqn:Z end;[apply bool_decide_spec in Z;contradiction|].
split;[|intros _;exact H].
change(owed C(Some(panSem.Return v))(empty_locals s))with(C*room s);cbn[negb prefix_grade option_map]in W.
assert(X:forall a b:N,Some a=Some b ->a=b)by(intros ? ? [=];assumption);apply X in W;clear X;nia.
Qed.
End From.
Definition read_body:=function_body guestFn_ws_get_storage.
Definition read_rest:=match read_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_same:=match read_rest with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_tail:=match read_same with Seq _ q=>q|_=>panLang.Skip end.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:reached_budget root start(function_body guestFn_ws_storage_root_of)a ->reached_budget root start(function_body guestFn_memeq)n ->
reached_budget root start read_rest m ->m<=b+56*C ->
statement_steps read_rest+(n+100)<=b ->
returns_paid C root start read_body(statement_steps read_body+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(paid_from C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]read_rest)(statement_steps read_body+(a+b))).
refine(bind_from C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(called_code _ _ _ _ _ _ _ M En root_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(called_code _ _ _ _ _ _ _ M En root_code)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start read_rest _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in *.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
refine(kept_from C(room s)u read_rest m b 56 Mu Hu _ Kept _ Le);[vm_compute;reflexivity|intros r t k E good W;exact(Rest u r t k Ru Mu E good W)]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w & ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=statement_steps read_rest+(n+(b-(statement_steps read_rest+n))))by lia;rewrite Small'.
change(paid_from C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(statement_steps read_rest+(n+(b-(statement_steps read_rest+n))))).
refine(bind_from C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(called_code _ _ _ _ _ _ _ Mu En1 equal_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(called_code _ _ _ _ _ _ _ Mu En1 equal_code)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs & X & L & _);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),Qz3f77.memeq_lookup in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _.
split;reflexivity. }
pose proof(memeq_self _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(leave_from C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1)
(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1 & X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with |-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity) end;lia.
Qed.
End Read.
(** ** The price of the entry *)
Definition decoder_fact:=fact0 "decode_witness_to_mpt" 8612008928130364014798.
Definition entry_map:=storage_map[decoder_fact].
Definition read_flat:=(plain_at entry_map(function_body guestFn_ws_storage_root_of),normal_lookup entry_map(strlit "memeq"),plain_at entry_map read_rest).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(statement_steps read_rest+(n+100))(m-56*C) in Some(statement_steps read_body+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name) then read_price C else None.
Definition pre_price C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(low_rate C)no_mark 60(function_body guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name) then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(top_rate C)no_mark 60(function_body guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name) then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(full_rate C)no_mark 60 storage_scan_body.
Local Opaque sharp_low sharp_rows sharp_loops paid_quote normal_lookup entry_map.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Dec:given_on root start decoder_fact.
Lemma entry_env:reached_env root start(normal_lookup entry_map).
Proof. exact(storage_env root start[decoder_fact](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->returns_paid C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq (a b:N):Some a=Some b ->a=b.
Proof. intros [=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->returns_paid C root start read_body n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(read_paid root start C a m r _(plain_at_ok root start entry_map entry_env _ _ Q1)_(plain_at_ok root start entry_map entry_env _ _ Q3)_(N.le_max_l _ _));[|match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ Qz3f77.memeq_lookup Q2).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->returns_paid C root start p n ->forall ps body rt,FLOOKUP guest_table(strlit f)=Some(ps,(body,rt)) ->returns_paid C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"read_body. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(function_body guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(function_body guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP guest_table f=Some(ps,(body,rt)) ->rate f=Some n ->returns_paid C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(plain_at entry_map)(normal_lookup entry_map)rate no_mark 60 p=Some n ->returns_paid C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(plain_at entry_map)(normal_lookup entry_map)rate no_mark root start(plain_at_ok root start entry_map entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->returns_paid C root start storage_scan_body n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition storage_rate:N:=154000000000000000000.
Definition storage_row_price:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate storage_rate with Some n=>n=?storage_row_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma paid_inside {F} C root(start:state 64 F)q z p n:reached root start q z ->returns_paid C root start p n ->returns_paid C q z p n.
Proof. intros At P s Re M H;exact(P s(reached_trans _ _ _ _ _ _ At Re)M H). Qed.
(** One entry of an inner storage table, at every covered start; the only input is the price of the decoder, which is proved. *)
Theorem storage_row_rate:covered_starts(fun _ _ s0 k=>returns_paid storage_rate Qz15.entry_call(set_clock k s0)storage_scan_body storage_row_price).
Proof.
refine(covered_map _ _ _ decoder_capped);intros input ctxt s0 k D.
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok Qz15.entry_call(set_clock k s0)storage_rate _ _ Q).
intros ps p sh E;change(fst decoder_fact)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "decode_witness_to_mpt"))=Some Qz3f8d.decoder_body) by (vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qz408c.

Module Qz408d.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.

Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz124 Qz125 Qz116 Qz1ec Qz1f2 Qz1f4 Qz2b0 Qz2b2 Qz147e Qz2aa Qz2af Qz1d1 Qz1c0 Qz1bd Qz9c Qz2a6 Qz1480 Qz1481 Qz2b3 Qz1482 Qz1678 Qz2b5 Qz4001.
Import Qz2ef Qz4081 Qz4084.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4085 Qz4087 Qz7b1 Qz7b0 Qz4088.
Import HostMemory.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8d Qz3fb3 Qz4007 Qz3f6c Qz3f6d Qz408c.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
(** * The price of update_builder_from_tx at one state, with work that heap growth pays *)
Definition accounts_at {F}(b:state 64 F):=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot b tx 16 acc /\leaf_table_slot b acc 24 c /\w2n c<=2097152.
Section Pointwise.
Context {F:Type}.
Variable C:N.
Lemma rate_at (D:N)(s:state 64 F)p b:C<=D ->floor_ok p=true ->mapped s ->has_heap s ->paid_at C s p b ->paid_at D s p b.
Proof.
intros Le Ok M H P r t k E Nt W;destruct(P r t k E Nt W)as(X & Y);split;[|exact Y].
unfold owed in *;destruct(resumes r)eqn:R;[pose proof(proj1(floor_room p s t r Ok M H E R));replace D with(C+(D-C))by lia;nia|nia].
Qed.
End Pointwise.
Definition account_loop:prog 64:=While(table_guard(strlit "i")(strlit "cap"))account_scan_body.
Definition builder_paid_price tail:N:=statement_steps builder_program+(statement_steps builder_after_index+(statement_steps account_scan_region+(statement_steps after_account_count+
(1+((statement_steps account_loop+(statement_steps account_loop+account_row_price)*2097152)+tail))))).
Lemma account_body_floor:floor_ok account_scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma account_loop_split:after_account_count=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq account_loop storage_outer_tail).
Proof. reflexivity. Qed.
Local Opaque account_scan_body storage_outer_tail source_work.
Lemma table_loaded {F}(z:state 64 F)tx acc v:FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot z tx 16 acc ->eval z account_table_arg=Some v ->v=ValWord acc.
Proof.
intros Ts(Ds & Gs)V;unfold account_table_arg in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _) in V;[|discriminate V];unfold gas_cell in Gs.
change(n2w 16+n2w 0)%w with(n2w 16:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity.
Qed.
(** The walk through update_builder_from_tx from the state after the call. *)
Theorem builder_paid {F}(C:N)(s:state 64 F)tail:mapped s ->accounts_at s ->
(forall z,reached builder_program s storage_outer_tail z ->mapped z ->has_heap z ->paid_at C z storage_outer_tail tail) ->
paid_at C s builder_program(builder_paid_price tail).
Proof.
intros M(H & tx & acc & m & Ts & Slot & Cell & Le)Tail;unfold builder_paid_price.
pose proof(reached_root builder_program s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(statement_steps builder_program)with(statement_steps(Dec(strlit "idx")One(Var Global(strlit "bal_index"))builder_after_index))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold builder_after_index in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(table_loaded y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:has_word z(strlit "aw")acc)by(unfold has_word;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:leaf_table_slot z acc 24 m)by exact Cell.
replace(statement_steps account_scan_region)with(statement_steps(Dec(strlit "cap")One(table_length_arg(strlit "aw"))after_account_count))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(read_table_count z _ acc m c Az Cz Vc)as ->.
rewrite account_loop_split in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(at_mono C u _ _ _(count_rounds C builder_program s u(strlit "i")(strlit "cap")account_scan_body account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(paid_flat C _ _ _ _ account_body_floor(everywhere_reached _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold has_word;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold has_word;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.add_le_mono_l,N.mul_le_mono_l;exact Le.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop storage_outer_tail)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Qz408d.

Module Qz408e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz2ab Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz3fb7 Qz3fc7.
Import Qz7b0 Qz7b1 Qz9f1 Qz4043 Qz3ff6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * Where update_builder_from_tx starts, inside one transaction and inside one system call *)
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition top_mark(p:prog 64):bool:=match p with Dec k _ (Var Global g) _=>bool_decide(k=strlit "idx") &&bool_decide(g=strlit "bal_index")|_=>false end.
Example top_scope:
forallb(excluded_entry top_mark below_prep)(functions guestAst)=true /\
match builder_program with Dec _ _ _ q=>excludes_site top_mark below_prep q|_=>false end=true.
Proof. split;vm_compute;reflexivity. Qed.
Example top_merge_cut:
forallb(cut_entry merge_mark top_mark below_prep)(functions guestAst)=true /\
before_cut merge_mark top_mark below_prep tx_body=true /\
before_cut merge_mark top_mark below_prep builder_program=false /\
guest_sites merge_mark tx_body=[system_incorporate_call;system_incorporate_call;system_incorporate_call;system_incorporate_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_cut:
forallb(cut_entry sys_merge_mark top_mark below_prep)(functions guestAst)=true /\
before_cut sys_merge_mark top_mark below_prep sys_body=true /\
before_cut sys_merge_mark top_mark below_prep builder_program=false /\
guest_sites sys_merge_mark sys_body=[system_incorporate_then_mark;system_incorporate_then_mark].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example top_sys_tail:exists q,system_incorporate_then_mark=Seq system_incorporate_call q /\excludes_site top_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_incorporation_split:exists q,function_body guestFn_incorporate_tx_into_block=Seq builder_incorporation_call q /\excludes_site top_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example top_marked:top_mark builder_program=true.
Proof. vm_compute;reflexivity. Qed.
Example top_site_marks:top_mark system_incorporate_call=false /\top_mark builder_incorporation_call=false /\top_mark system_incorporate_then_mark=false.
Proof. repeat split;reflexivity. Qed.
Example top_decl:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(builder_program,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque builder_program excludes_site system_incorporate_then_mark.
Lemma top_code {F}(p:prog 64)(s t:state 64 F):code s=guest_table ->evaluate(p,s)=(None,t) ->code t=guest_table.
Proof. intros C E;exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq p Skip) s) (seq_right_run _ _ _ _ E))). Qed.
Lemma no_top {F}(s u:state 64 F) p:code s=guest_table ->excludes_site top_mark below_prep p=true ->reached p s builder_program u ->False.
Proof. intros C E R;pose proof(excluded_reach _ _ (proj1 top_scope) p s _ u C E R)as Bad;rewrite top_marked in Bad;discriminate Bad. Qed.
Example top_unfold:exists sh e q,builder_program=Dec(strlit "idx")sh e q /\excludes_site top_mark below_prep q=true.
Proof. do 3 eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Lemma top_self {F}(z st:state 64 F):code z=guest_table ->reached builder_program z builder_program st ->st=z.
Proof.
intros C R;destruct top_unfold as(sh & e & q & E & X);rewrite E in R at 1;destruct(dec_head _ _ _ _ _ _ _ R)as[(_ & S)|(v & V & _ & R1)];[exact S|].
exfalso;exact(no_top (set_var(strlit "idx")v z) st q C X R1).
Qed.
(** From the call of incorporate_tx_into_block. *)
Lemma top_from_call {F}(inc st:state 64 F):code inc=guest_table ->reached system_incorporate_call inc builder_program st ->
exists b,reached system_incorporate_call inc builder_incorporation_call b /\state_frame b=state_frame inc /\state_frame st=state_frame b.
Proof.
intros Ci Path;destruct top_site_marks as(N1 & N2 & _).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(builder_program=system_incorporate_call)in E;rewrite <-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct top_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q (top_code _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(builder_program=builder_incorporation_call)in E;rewrite <-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=builder_program).
{ unfold lookup_code in L2;rewrite Cb,top_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(top_self (set_locals ls2(dec_clock b)) st Cb In4);reflexivity.
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=guest_table ->reached tx_body sys builder_program st ->
exists inc b,reached tx_body sys system_incorporate_call inc /\reached system_incorporate_call inc builder_incorporation_call b /\state_frame b=state_frame inc /\state_frame st=state_frame b.
Proof.
intros C R;destruct top_merge_cut as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_call)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(top_from_call inc st(path_code _ _ C _ _ Seen)Path)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
Theorem system_builder_origin {F}(sys st:state 64 F):code sys=guest_table ->reached sys_body sys builder_program st ->
exists inc b,reached sys_body sys system_incorporate_then_mark inc /\reached system_incorporate_call inc builder_incorporation_call b /\state_frame b=state_frame inc /\state_frame st=state_frame b.
Proof.
intros C R;destruct top_sys_cut as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_then_mark)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q & Eq & Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q (top_code _ _ _ Ci Et) Xq Later). }
destruct(top_from_call inc st Ci In1b)as(b & A);exists inc,b;exact(conj Seen A).
Qed.
End Qz408e.

Module Qz408f.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qzca8 Qzeb Qz6f Qza1 Qzff3 Qzaf Qz7cd Qz5d5.
Import Qz19c1 Qzc8e Qz6c5 Qz70.
Import Qzc8f Qzc91 Qz351 Qz34e.
Import Qz1833 Qz1832 Qz2e3 Qz30f.
Import Qz459 Qz953 Qzcfb Qz208 Qzd37 Qz1752 Qz1753 Qzd6a Qza16 Qz248.
Import Qz3ce Qz150c Qz1754 Qz1488.
Import Qzd83 Qzd7f Qzd77 Qz1564 Qz822 Qzb0 Qz24f Qz1d5.
Import Qz1756 Qz4b6.
Import Qz7ad Qz339 Qz33b Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz96 Qz9f2 Qz9c9.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz86f Qzde2.
Import Qz1306 Qz20f7 Qzd Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz7ca Qz9ab Qz30ef Qz30f0 Qz9ca Qzd14 Qz1a0 Qzc7.
Import Qz30f1 Qz19c4.
Import Qz1865 Qz1bd Qza0c Qz819 Qz3c6 Qz1855 Qz2ab Qz250 Qz24e Qzdaa Qza14 Qz7b1 Qza0 Qz7b0 Qzfff.
Import Qz9b.
Import Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37db Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c.
Import Qz37e3.
Import Qz1480 Qz1481 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz3fc7 Qz3fbb.
Import Qz3b8d Qz375c Qz4043 Qz4047 Qz4046 Qz404b Qz19c8 Qz1aa8 Qze2a Qze29 Qz1e76.
Import Qz1482 Qz147f Qz4082 Qz4088 Qz4084.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(** * The outer table and every inner table at the storage part of update_builder_from_tx, in every covered run *)
Theorem joint_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
merge_scan_inputs start lower ->
forall sys (z:S),reached Qz15.entry_call start tx_body sys ->reached tx_body sys storage_outer_tail z ->lower+1<=clock z ->joint_at(lower+1)z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(tail_origin sys z (path_code _ _ (proj1 M) _ _ Root) At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3;pose proof(path_clock_bound _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(count_initial_order input ctxt s0 k (lower+1) sys bo arr pl rows n bs cell D U P Places Root ltac:(lia) State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:entry_cache start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(count_owner_cache start sys o inc inc bs pl rows n bo arr M Root Route (ex_intro _ cell Cat) Cache _).
destruct(packet_scan_entry_from_work out start sys o inc inc bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(builder_directory_apart out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr (lower+1) D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA (ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs & Cover) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work)). }
exact(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources (lower+1) M
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Route(reached_trans _ _ _ _ _ _ Build Tail))) Tabs Cover Dir All).
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_joint:covered_starts(fun _ _ s0 k=>forall sys z,reached Qz15.entry_call(set_clock k s0) tx_body sys ->reached tx_body sys storage_outer_tail z ->joint_counts z).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys z Root At.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(joint_more 1 z(joint_from_scans input ctxt s0 (k+1) 0 D U1 P1 Scans (more_clock 1 sys) (more_clock 1 z)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ At) (N.le_add_l _ _))).
Qed.
End Facts.
End Qz408f.

Module Qz4090.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz1db Qz250 Qz1d1 Qz4b6 Qz30f.
Import words alignment.
Import SourceSemantics.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz250 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Import finite_map.
Import panLang.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import SourceSemantics.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz3b79 Qzffd Qz86f Qzde2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Import HostMemory.
Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.
Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1855 Qz2ab Qz250 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37db Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c Qz3b8d.
Import Qz37e3.
Import Qz147f Qz1480 Qz1481 Qz1482 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz4082 Qz3fc7 Qz3fbb.
Import Qz2ab8.
Import finite_map.
Import panSem panProps.
Import Qz408d Qz9c Qz1bd Qz9b Qz408f Qz4001 Qz432.
Open Scope N_scope.
Import Qzca8 Qzeb Qz6f Qza1 Qzff3 Qzaf Qz7cd Qz5d5.
Import Qz19c1 Qzc8e Qz6c5 Qz70.
Import Qzc8f Qzc91 Qz351 Qz34e.
Import Qz1833 Qz1832 Qz2e3 Qz30f.
Import Qz459 Qz953 Qzcfb Qz208 Qzd37 Qz1752 Qz1753 Qzd6a Qza16 Qz248.
Import Qz3ce Qz150c Qz1754 Qz1488.
Import Qzd83 Qzd7f Qzd77 Qz1564 Qz822 Qzb0 Qz24f Qz1d5.
Import Qz1756 Qz4b6.
Import Qz7ad Qz339 Qz33b Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz96 Qz9f2 Qz9c9.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz86f Qzde2.
Import Qz1306 Qz20f7 Qzd Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz7ca Qz9ab Qz30ef Qz30f0 Qz9ca Qzd14 Qz1a0 Qzc7.
Import Qz30f1 Qz19c4.
Import Qz1865 Qz1bd Qza0c Qz819 Qz3c6 Qz1855 Qz2ab Qz250 Qz24e Qzdaa Qza14 Qz7b1 Qza0 Qz7b0 Qzfff.
Import Qz9b.
Import Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37db Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c.
Import Qz37e3.
Import Qz1480 Qz1481 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz3fc7 Qz3fbb.
Import Qz3b8d Qz375c Qz4043 Qz4047 Qz4046 Qz404b Qz19c8 Qz1aa8 Qze2a Qze29 Qz1e76.
Import Qz1482 Qz147f Qz4082 Qz4088 Qz4084.
Import finite_map.
Import panSem panProps.
Import Qz408d Qz9c Qz1bd Qz9b Qz408f Qz4001 Qz432.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * The account table of the transaction where update_builder_from_tx is called *)
Lemma owned_accounts (b:S)bs tx msg fence first owns:runtime_tables_owning b bs tx msg fence first owns ->accounts_at b.
Proof.
intros(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot b tx 16(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(single_entries b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Theorem accounts_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in merge_scan_inputs start lower ->
forall sys inc (b:S),reached Qz15.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->lower+1<=clock inc ->accounts_at b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Input).
exact(owned_accounts b _ _ _ _ _ _(proj1(proj1 Input))).
Qed.
Lemma accounts_clock {F}(c:N)(b:state 64 F):accounts_at(more_clock c b) ->accounts_at b.
Proof. exact(fun H=>H). Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_accounts:covered_starts(fun _ _ s0 k=>forall sys inc (b:S),reached Qz15.entry_call(set_clock k s0)tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_at b).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys inc b Root Route Build Frame.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(accounts_clock 1 b(accounts_from_scans input ctxt s0 (k+1) 0 D Scans (more_clock 1 sys)(more_clock 1 inc)(more_clock 1 b)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ Route) (more_reached 1 _ _ _ _ Build) Frame (N.le_add_l _ _))).
Qed.
End Facts.
End Qz4090.

Module Qz4091.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.

Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz124 Qz125 Qz116 Qz1ec Qz1f2 Qz1f4 Qz2b0 Qz2b2 Qz147e Qz2aa Qz2af Qz1d1 Qz1c0 Qz1bd Qz9c Qz2a6 Qz1480 Qz1481 Qz2b3 Qz1482 Qz1678 Qz2b5 Qz4001.
Import Qz2ef Qz4081 Qz4084.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4085 Qz4087 Qz7b1 Qz7b0 Qz4088.
Import HostMemory.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8d Qz3fb3 Qz4007 Qz3f6c Qz3f6d Qz408c.

Import Qza0 Qz2e32 Qz2e33 Qz3f6c Qz3fba Qz1e2 Qz1dd Qz408d Qz408e Qz408f Qz4090.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
(** * The price of update_builder_from_tx in every transaction of every covered run *)
Lemma accounts_frame {F}(b s:state 64 F):state_frame s=state_frame b ->accounts_at b ->accounts_at s.
Proof. intros E H;change(accounts_at(state_frame s));rewrite E;exact H. Qed.
Definition transaction_rate:N:=200000000000000000000.
Definition builder_literal:N:=Eval vm_compute in builder_paid_price(tail_joint storage_row_price).
Lemma builder_literal_eq:builder_paid_price(tail_joint storage_row_price)=builder_literal.
Proof. vm_cast_no_check(eq_refl builder_literal). Qed.


Example builder_floor:floor_ok builder_program=true.
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_paid:covered_starts(fun _ _ s0 k=>forall sys,reached Qz15.entry_call(set_clock k s0)tx_body sys ->
returns_paid transaction_rate tx_body sys(function_body guestFn_update_builder_from_tx)builder_literal).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)storage_row_rate)))).
intros input ctxt s0 k(Facts & Accounts & Joint & Rate)sys Root s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at transaction_rate s builder_program builder_literal).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at storage_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;apply tail_joint_paid;[exact Mz|exact Hz|exact(Joint sys z Root(reached_trans _ _ _ _ _ _ At Rz))|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qz4091.

Module Qz4092.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz7b0 Qz7b1 Qz2ab Qz9f1 Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz7a8 Qz3fb7 Qz3fc7 Qz4043.
Import Qz3ff6 Qz4047.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * Where the merge of a transaction into its block starts, inside one system call *)
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_seed_cut:
forallb(cut_entry sys_merge_mark seed_mark below_merge)(functions guestAst)=true /\
before_cut sys_merge_mark seed_mark below_merge sys_body=true /\
before_cut sys_merge_mark seed_mark below_merge merge_program=false /\
guest_sites sys_merge_mark sys_body=[system_incorporate_then_mark;system_incorporate_then_mark].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_seed_tail:exists q,system_incorporate_then_mark=Seq system_incorporate_call q /\excludes_site seed_mark below_merge q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example then_mark_unseeded:seed_mark system_incorporate_then_mark=false.
Proof. reflexivity. Qed.
Local Opaque merge_program excludes_site system_incorporate_then_mark.
Lemma merge_from_call {F}(inc s:state 64 F):code inc=guest_table ->reached system_incorporate_call inc merge_program s ->
exists b final,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\evaluate(builder_incorporation_call,b)=(None,final) /\
reached system_incorporate_call inc merge_program s /\state_frame s=state_frame final /\clock s<=clock final.
Proof.
intros Ci Path;destruct seed_site_marks as(_ & N1 & N2).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(merge_program=system_incorporate_call)in E;rewrite <-E in N1;rewrite merge_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
{ exfalso;pose proof(excluded_reach _ _ (proj1 builder_unmarked) _ b _ s Cb (proj2 builder_unmarked) In3)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
assert(Ct:code t=guest_table)by exact(none_code _ _ _ Cb Et).
pose proof(reached_child _ _ _ _ _ _ Enter (seq_right_run _ _ _ _ Et))as Go.
destruct(seq_head _ _ _ _ _ Later)as[(E & _)|[In4|(y & Ey & Last)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
2:{ exfalso;pose proof(excluded_reach _ _ (proj1 seed_scope) _ y _ s (none_code _ _ _ Ct Ey) (proj2 seed_scope) Last)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
pose proof(reached_child _ _ _ _ _ _ Go (seq_left_run _ _ _))as AtMerge.
pose proof(reached_trans _ _ _ _ _ _ AtMerge In4)as Whole.
destruct(discard_head _ _ _ _ _ In4)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In5)].
{ exfalso;change(merge_program=merge_incorporation_call)in E;rewrite <-E in N2;rewrite merge_marked in N2;discriminate N2. }
assert(E2:body2=merge_program).
{ unfold lookup_code in L2;rewrite Ct,merge_root_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
subst body2.
assert(s=set_locals ls2(dec_clock t))as Es.
{ exact(merge_self (set_locals ls2(dec_clock t)) s Ct In5). }
exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|split;[exact Whole|]]]].
rewrite Es;split;[reflexivity|change(clock t-1<=clock t);lia].
Qed.
Theorem system_merge_origin {F}(sys s:state 64 F):code sys=guest_table ->reached sys_body sys merge_program s ->
exists inc b final,reached sys_body sys system_incorporate_then_mark inc /\reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\evaluate(builder_incorporation_call,b)=(None,final) /\
reached system_incorporate_call inc merge_program s /\state_frame s=state_frame final /\clock s<=clock final.
Proof.
intros C R;destruct sys_seed_cut as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_then_mark)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct sys_seed_tail as(q & Eq & Xq).
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[In1b|(t & Et & Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E,<-Eq,then_mark_unseeded in Bad1;discriminate Bad1. }
2:{ exfalso;assert(Ct:code t=guest_table)by exact(path_code _ _ Ci _ _(reached_child _ _ _ _ _ _(reached_root(Seq system_incorporate_call Skip)inc)(seq_right_run _ _ _ _ Et))).
pose proof(excluded_reach _ _ (proj1 seed_scope) _ t _ s Ct Xq Later)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
destruct(merge_from_call inc s Ci In1b)as(b & final & A);exists inc,b,final;exact(conj Seen A).
Qed.
End Qz4092.

Module Qz4093.




Import Classical.
Import Ast HostMemory.

Import Qz318d Qz31c0 Qz1148 Qzc9d Qzca8 Qz3ce Qzd0b Qz385a Qz1757 Qz14c0 Qz17f6 Qz17f7 Qz17f8 Qz1006 Qz78e Qz17fc Qzd6a Qz17fb Qz17fd Qz180e Qz37e0 Qz10d8 Qz1059 Qz108e Qzc97 Qz105a Qz1068 Qz10fc Qz1108 Qz1109 Qz10d9 Qz3d5 Qz10e5 Qz10f2 Qz1b5c Qz1005 Qz1003 Qz10e9 Qz1105 Qz1106 Qz1b60 Qz1b61 Qz1b62 Qz110a Qz108b Qz10ff Qz10e2 Qz174f Qze82 Qz1b63 Qz1b64 Qz10b2 Qz10ae Qz1004 Qz1b65 Qz1b6d Qz1b6c Qz14dd Qz1b6e Qz2fc Qz5f2 Qz1b6f Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3 Qz2dd9 Qz1b75 Qz2dda Qz185b Qzfff Qz1b74 Qz1b72 Qz2ddb Qz10c3 Qz1b70 Qz2de0 Qz36dd Qz36de Qz17fe Qz36df Qz36e0 Qz2dd3 Qz1b71 Qz228e Qz1a72 Qz1908 Qz1909 Qz118a Qz37f2 Qz347b Qz3480 Qz349a Qz3479 Qz18d2 Qz1ec9 Qz1188 Qz2586 Qz385f Qz385b Qz37f3 Qz1e8d Qz3860 Qz37f5 Qz1ccd Qz2361 Qz2360 Qz2355 Qzeca Qz205c Qz17b6 Qz37f0 Qz3861 Qz3863 Qz10bb Qz3487 Qz3865 Qz3864 Qz3868 Qz386b ReceiptHistoryRelocationStep Qz3410 ReceiptHistoryCoveredDestroy Qz17ca Qz223c Qz1a71 Qz1ac2 Qz118f Qz303e Qz3208 Qz3209 Qz303d Qz2dab Qz18d5 Qz22cc Qz18b7 Qz1a8b Qz3326 Qz2cb2 Qz190b Qz17be Qz2d9d Qz3328 Qz1a8a Qz3329 Qz2da0 Qz2da1 Qz34c8 Qz33e1 Qz33e2 Qz386d Qz386f Qz3870 Qz37e1 Qz37e2 Qz3857 Qz3769 Qz3488 Qz10ba Qz3858 Qz3859 Qz36d8 Qz36d2 Qz3593 Qz1758 Qz36db Qz10b0 Qz10b4 Qz2dcb Qz36d9 Qz185c Qz1859 Qz10ce Qz10d3 Qz36d7 Qz1856 Qz3871 Qz347a.

Import Qz3872 Qz3873 Qz2790 Qz1834 Qz10be Qz1dcb Qz1a5f Qz45b Qz3874 Qz349c Qz30ee Qz30ea Qz18b2 Qz2d8e Qz320a Qz18c8 Qz2d8d Qz2d8b Qz2004 Qz1e3d Qz1e3c Qz2de5 Qz349d Qz190e Qz31cf Qz31d6 Qz2e71 Qz30e8 Qz2e70 Qz31ea Qz186a Qz2d81 Qz2d83 Qz1e3a Qz2de4 Qz3489 Qz3499 Qz2ded Qz1869 Qz18c4 Qz35ba Qz3875 Qz3876 Qz30e7 Qz3877 Qz3880 Qz2d8c Qz3881 Qz3882 Qz3884 Qz388a Qz388b Qz193d.
Import SourceSemantics.
Import finite_map.
Import Qz89a Qz13ef Qz13f0 Qz2bf Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601 Qz1602 Qz1603 Qz1604 Qz15fc Qz1605 Qz1606 Qz82b Qze24 Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz5b4 Qz1600 Qz1434 Qz7e7 Qz1539 Qz825 Qz827 Qz829 Qz160c Qz160d Qzf12 Qz1610 Qz19e Qz1b5 Qz175 Qz199 Qz1b7 Qz1bc Qz1bf Qz511 Qz512 Qz513 Qz53f Qz53d Qz540 Qz546 Qz54c Qz55a Qz53e Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz55c Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz568 Qz569 Qz5a2 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38 Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47 Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b Qz510 Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz1aa Qz52c Qza10 Qza0e Qza13 Qze19 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534 Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze33 Qze52 Qz15f5 Qz15f6 Qz165f Qz1660 Qz821 Qz837 Qz804 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz1435 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz7f9 Qz7fa Qz7fe Qz1663 Qz1664 Qz143b Qz13f4 Qz170 Qz7ff Qz824 Qz800 Qz826 Qz828 Qz93 Qz82a Qz1667 Qz1668 Qz166a Qzcec Qzced Qzcee Qz5bc Qz144b Qzd8d Qz1503 Qz152f Qz13f7 Qzf08 Qz13f8 Qz13f9 Qz498 Qz146d Qz14b8 Qz152d Qz152e Qz14b9 Qz1471 Qz145b Qz146c Qz1469 Qz1472 Qz145c Qzd0c Qze6c Qz8b Qzaa Qz1c Qzbc Qzc6 Qzae Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd3 Qzab Qz665 Qz5c6 Qza04 Qza05 Qza06 Qza08 Qza0a Qza0b Qze12 Qz146b Qz146a Qz13ec Qz1470 Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz193 Qz194 Qz1a7 Qz196 Qz1a8 Qz1a9 Qz526 Qz530 Qz757 Qz761 Qz75e Qz762 Qz763 Qz764 Qz766 Qz52d Qz765 Qz529 Qz76a Qz76b Qz76c Qz772 Qzd8e Qz76f Qz768 Qzd8f Qzd91 Qzd92 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22 Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzc96 Qz10db Qzc92 Qz10dc Qzce6 Qz10f7 Qz166c Qz166d Qz166e Qz1670 Qz1672 Qz166f Qz1673 Qz9be Qz1313 Qzcae Qzcaa Qzc77 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import words alignment.
Import Qz19f9 Qz160e Qz1669 Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz356c Qz3576 Qz3566 Qz3755 Qz3756.
Import Base.
Import Qz1a44 Qz1568 Qz1a22 Qz1a19 Qz1a38 Qz1a3b Qz1a16 Qz1a18 Qz2adb Qz1997 Qz1949 Qz1a59 Qz176e Qz1682 Qz1681 Qz1683 Qz1953 Qz2adc Qz2a35 Qz1a58 Qz15aa Qz349f Qz17ea Qz34a5 Qz34a8 Qz34a9 Qz37d8 Qz3763 Qz37cb Qz37d7 Qz34a0 Qz34b3 Qz15ac Qz112f Qz131b Qz1301 Qze77 Qze7a Qze7c Qze86 Qze89 Qze9f Qzea2 Qzea4 Qze92 Qzece Qzed2 Qzedb Qz1160 Qz175b Qz115f Qz115c Qz115d Qz873 Qz175a Qz15a0 Qzedc Qz175c Qz175d Qz175e Qze8d Qzdea Qze94 Qzedf Qzb05 Qzf1e Qz175f Qz1760 Qz1761 Qz1762 Qz1579 Qz1585 Qz156e Qz1777 Qz1779 Qz1789 Qz178a Qz178b Qz12e4 Qz27d Qz1790 Qz17d9 Qz17da Qz17db Qz17dc Qz17e0 Qz17e1 Qz1153 Qz1154 Qzb15 Qzb16 Qz17e2 Qzd6 Qz344 Qz346 Qz347 Qz34a Qz86e Qz9ea Qz373 Qz86f Qze0b Qzf66 Qzea0 Qz17e3 Qz1eb Qz9dc Qz9e3 Qz5dc Qze8b Qz9d7 Qzb12 Qz9e7 Qz9e9 Qzcfc Qza03 Qzcf4 Qzafd Qzd03 Qzd07 Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13 Qzd01 Qzd1b Qz17e9 Qzea1 Qz50d Qzd2 Qz86b Qz86d Qz86c Qz5ed Qze87 Qze88 Qz89f Qz9ae Qzaf9 Qzafa Qzafc Qz9cd Qz989 Qzb01 Qz9db Qzb13 Qzb14 Qz5f7 Qz508 Qz641 Qzb00 Qzb1a Qzd05 Qzcf3 Qze7f Qz8e7 Qz5ce Qz5cf Qz5cc Qz79e Qz507 Qz1f2 Qzc8 Qz1f0 Qz1f4 Qz3cd Qz50b Qz50c Qz50e Qzd15 Qz9a4 Qz839 Qz81a Qz9a5 Qzd76 Qzd7e Qzcf2 Qzcf5 Qzcf6 Qz1ef8 Qze7e Qz1314 Qz1813 Qz311a Qz3122 Qze7d Qze80 Qze81 Qzd7c Qze75 Qzd1a Qzd0e Qze7b Qze85 Qzcf7 Qzafb Qze79 Qz3121 Qz3123 Qz17f0 Qz1f0d Qz17ee Qz3125 Qz3126 Qz312e Qz1cdf Qze8c Qzdaa Qze9e Qzed1 Qz324 Qzed0 Qz3124 Qzea3 Qze8f Qzedd Qz312f Qz3130 Qz3131 Qz3137 Qzee6 Qz2657 Qzeb1 Qz3127 Qz264b Qz1f0b Qz1990 Qz313b Qz3138 Qz313c Qz3141 Qz3142 Qz3143 Qz17e8 Qz17ed Qz114c Qz150a Qz2649 Qz3144 Qz17eb Qz334a Qz3390 Qz3349 Qz332e Qz3391 Qz3350 Qz316f Qz33d8 Qz33d7 Qz33d6 Qz33c9 Qz33ca Qz3351 Qz33db Qz33da Qz33d5 Qz33d4 Qz33d2 Qz33d1 Qz33d0 Qz33ce Qz33cf Qz33cd Qz31d1 Qz33dc Qz1966 Qz33dd Qz1f73 Qz335e Qz315a Qz33e8 Qz33e5 Qz33e6 Qz33e7 Qz33eb Qz3403 Qz331f Qz340a Qz334d Qz3405 Qz3327 Qz340b Qz3423 Qz3422 Qz342d Qz3436 Qz3447 Qz3358 Qz3360 Qz3305 Qz335c Qz3448 Qz338e Qz32f9 Qz3301 Qz3303 Qz3158 Qz3019 Qz3016 Qz2429 Qz1230 Qz1b33 Qz5dd Qz3bb Qzec0 Qz4af Qz1f77 Qz1c65 Qzf68 Qz1ee9 Qz1eea Qz1b3f Qz876 Qze6e Qz1ac0 Qz1ed1 Qz1ed4 Qz1ed6 Qz1eda Qz1191 Qz1197 Qz1ede Qz1abb Qz1ee2 Qz1ee3 Qz1ee4 Qz12ca Qz118d Qz95e Qz1c61 Qz1b4d Qz1b49 Qz1b4c Qz1c63 Qz1c5e Qz4bc Qz1cb8 Qz2011 Qz16d1 Qz1b85 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz1b97 Qz200b Qz200c Qz200d Qz200e Qz200f Qz1b34 Qz1b83 Qz11c0 Qz11c3 Qz11c5 Qz11c6 Qz1c81 Qzf1a Qz13d9 Qz13da Qz13e6 Qz13ff Qz1400 Qz983 Qz1239 Qz6f7 Qz6e7 Qz6df Qz369 Qz6e8 Qz1c74 Qz1c75 Qz1c76 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e Qz1c80 Qz1fe8 Qz191c Qz1ffb Qz1ffc Qz2016 Qz1eeb Qz1ff1 Qz1ff2 Qz1ff3 Qz1fef Qz130b Qz2017 Qz1ca6 Qz1b40 Qz1b3d Qz861 Qz85a Qz85e Qz85c Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz7a4 Qz13cc Qz85b Qz85f Qz860 Qz1fe9 Qz1ff0 Qz760 Qz13e4 Qz14 Qz7b Qz7c Qz13 Qz1f Qzee Qz25 Qz71 Qz73 Qz8d Qz84 Qz122 Qz127 Qz117 Qz121d Qz1219 Qzf0d Qz1218 Qz121f Qz488 Qz1221 Qz4a6 Qz1222 Qz1ae2 Qz1ade Qz1ae0 Qz1aec Qz171d Qz4ff Qz423 Qz1ba Qz277 Qz278 Qz982 Qz27b Qz4fe Qze08 Qze09 Qzdac Qzdab Qze06 Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4 Qzf0c Qzf14 Qzf64 Qzf65 Qzf67 Qza0f Qzf74 Qzf73 Qzf77 Qzf78 Qzf75 Qzf7b Qzf7f Qz986 Qz490 Qzf7d Qzf69 Qz279 Qzf80 Qzf81 Qzf83 Qzf85 Qzf9d Qzf9e Qzfa9 Qzfac Qzfae Qzfb4 Qz1b7d Qz233 Qz246 Qz268 Qz26c Qz26a Qz26e Qz26d Qz26f Qz270 Qz262 Qz264 Qz271 Qz272 Qz299 Qz29a Qz29b Qz2a0 Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab Qz2b6 Qz2b7 Qz2ad Qz2ac Qz144 Qz29d Qz116 Qz2c5 Qz1fc Qz285 Qz298 Qzfc Qzbf Qz368 Qz119 Qz145 Qz18d Qz104 Qz379 Qz871 Qz872 Qzefd Qz129 Qz13a Qza8 Qz1da Qz162 MessageFields Qz25b Qz25f Qz10f9 Qz1149 Qz10fa Qz1159 Qzd4 Qz1e9 Qz1fe Qzfc3 Qz1237 Qz205 Qz2019 Qz11c1 Qz1bf1 Qz1c70 Qz1c04 Qz1bfd Qz1c17 Qz1c0f Qz1c1d Qz1c1a Qz1401 Qz140f Qz1416 Qz201a Qz1bf2 Qz1c84 Qz1c83 Qz201b Qz1910 Qz1911 Qz1412 Qz1914 Qzef1 Qz1410 Qz1918 Qz1919 Qz17aa Qz1c05 Qz1ba8 Qz1b30 Qz1b27 Qzf17 Qz504 Qz500 Qz6f3 Qzf18 Qz506 Qz6eb Qz6ec Qz6f5 Qzf1b Qzf1c Qzf1d Qz1c82 Qz1c73 Qz201e Qz2020 Qz1417 Qz2022 Qz2024 Qz2026 Qz2029 Qz202b Qz202c Qz202d Qz1cb1 Qz1c85 Qz1c22 Qz1c2b Qz6de Qz10b3 Qz13b4 Qz13b9 Qzf5f Qzf5e Qz47a Qz4fb Qz4f9 Qz4ce Qz4c9 Qz4cf Qz4cd Qz4cc Qz1192 Qz2085 Qz2069 Qz2086 Qz95f Qz878 Qz13c2 Qz2d1 Qz2ce Qz2bb Qz25c Qz97c Qz1b08 Qz2cb Qz978 Qz979 Qz2cc Qz1b09 Qzda5 Qz97b Qz977 Qz2dd Qz2d6 Qz165 Qz164 Qz356 Qz2e5 Qz2d3 Qz358 Qz359 Qz2e7 Qz35a Qz35b Qz2db Qz366 Qz36c Qz376 Qz374 Qz37a Qz786 Qz37b Qz781 Qz951 Qz78a Qz967 Qz1ad3 Qz1ad2 Qz1ad4 Qz2cd Qz2c6 Qz1b0b Qz1b0a Qz1b0c Qz1acb Qz1b01 Qz1b0e Qz1af5 Qz97d Qz97a Qz1b14 Qz1af1 Qz1b19 Qzf34 Qzf37 Qzf76 Qz13d7 Qz13d8 Qz13de Qz13df Qz13dd Qz13d4 Qz13dc Qz13e0 Qz965 Qz981 Qz33c Qz204d Qz13d3 Qz1b80 Qz1c6e Qz1b7e Qz122f Qz2087 Qz1721 Qz97f Qz1ae4 Qz973 Qz120a Qz1227 Qz197a Qz1ae1 Qz143a Qz980 Qz1c6a Qz2344 Qz1a6c Qz1f69 Qz276d Qz2478 Qz250f Qz1adf Qz1aeb Qz122c Qz276e Qz1af0 Qz277d Qz1b0d Qz1b15 Qz1b10 Qz1acd Qz1add Qz1b11 Qz1212 Qz1b16 Qz1b17 Qz1b1a Qz1af6 Qz1c46 Qz2057 Qz496 Qz1c72 Qz21dd Qz1fea Qzf24 Qze66 Qz1d8b Qz1d9b Qz1cc8 Qz1cb5 Qz1d8c Qz20ee Qz116b Qz116d Qz1c00 Qz1d9a Qz20c6 Qz20e7 Qz1418 Qz1414 Qz1915 Qz1d91 Qz1bc3 Qz20e3 Qzf7e Qz1c2f Qz11f0 Qzf84 Qz962 Qz1e5 Qz11be Qze93 Qz11a8 Qz2fae Qz1f44 Qz1f40 Qz1f46 Qz1170 Qzf2c Qz1a87 Qz1d85 Qz2e8d Qz1cd0 Qz13eb Qz1d87 Qz1f41 Qz2e8a Qz1ced Qz20ed Qz20ef Qz1d88 Qz2faf Qz276b Qz3367 Qz1c02 Qz2013 Qz1c78 Qz2ead Qz1c06 Qz2fb0 Qz2fad Qz20f0 Qz344a Qz277a Qz4c0 Qz1bf5 Qz203d Qz4ab Qz2772 Qz754 Qz4a7 Qz247c Qz2773 Qz201 Qz35d Qz360 Qz9ec Qz950 Qz9f0 Qz9f2 Qz9eb Qz349 Qzd9a Qz34c Qzdde Qzddf Qzde0 Qzde1 Qz791 Qzde2 Qzde3 Qz79d Qzb17 Qz9ad Qzde5 Qzde6 Qzde7 Qz79a Qzd9d Qz10f Qzde8 Qzde9 Qz9aa Qz105 Qze96 Qz7a1 Qz918 Qz13b Qze97 Qze98 Qz5c2 Qz5c0 Qz12b Qzdfd Qze99 Qzf25 Qz247d Qz4a3 Qz344e Qz1a89 Qz344f Qz1a85 Qz203c Qz27c Qz1a88 Qz1ea8 Qz1ea9 Qz2481 Qz277f Qz2774 Qz2775 Qz378 Qz49a Qz276f Qz2770 Qz2479 Qz2487 Qz250d Qz231f Qz1f6a Qz1b20 Qz120e Qz121e Qz206e Qz497 Qz1aff Qz1b0f Qz3336 Qz3337 Qz3335 Qz333a Qz1207 Qz1ae7 Qz122e Qz4a5 Qz2343 Qz277e Qz2771 Qz333b Qz247a Qz3090 Qz202f Qz2483 Qz2480 Qz1a70 Qz1f6b Qz3338 Qz3069 Qz3322 Qz3084 Qz3087 Qz23b2 Qz306a Qz247e Qz307e Qz2ec8 Qz1be4 Qz1be5 Qz1d9f Qz1d9c Qz17cf Qz1974 Qz1936 Qz13fd Qz1983 Qz1982 Qz1793 Qz191 Qzd93 Qzdd1 Qz1976 Qz1984 Qz1985 Qz1c41 Qz1c44 Qz1c42 Qz1c43 Qz9f5 Qz9f6 Qzda1 Qz964 Qzf15 Qzf16 Qz2de Qzf55 Qz178c Qz480 Qz143 Qz18c0 Qz1980 Qz203b Qz1972 Qz1929 Qz1971 Qz196f Qz196e.

Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz1b52 Qz1b56 Qz1975 Qz17d0 Qz1248 Qz16c9 Qz2048 Qz1ebb Qz1970 Qz1ebc Qz1c9b Qz1223 Qz101 Qz1eba Qz165e Qz5d7 Qz463 Qz633 Qz168e Qze04 Qzd8c Qzee7 Qz361 Qz4d6 Qzeeb Qzeed Qzef3 Qzef4 Qzef0 Qzef2 Qzfe0 Qzf36 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3 Qz1256 Qz1053 Qz14c9 Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz640 Qz163 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz9f3 Qzd24 Qz993 Qz858 Qz5ec Qz7cf Qz345 Qzd28 Qzff9 Qz5d1 Qz7d0 Qz7d1 Qz341 Qz969 Qz850 Qz7ae Qz1009 Qz1008 Qz100a Qz5cb Qz647 Qzd25 Qzff5 Qz1007 Qzffa Qzd9 Qz166 Qz1d7 Qz98 Qz3eb Qz1d8 Qz789 Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz1518 Qzc41 Qz157f Qz157e Qz1150 Qzd04 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1559 Qz155b Qzdf8 Qzdfa Qz1485 Qz155a Qzebc Qzf46 Qz1576 Qz15b1 Qzdfc Qzebb Qz15b2 Qz1580 Qz15b3 Qze76 Qz169f Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1 Qz16a2 Qz1696 Qz16a4 Qz16a7 Qz16a5 Qz16a8 Qzcac Qz16ab Qz1698 Qz1699 Qz169a Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qzc1 Qzed Qzecf Qz1693 Qz381 Qzff Qz9a Qz383 Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1 Qz76 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz317 Qz25e Qz46b Qz46f Qz464 Qz7cc Qz7aa Qz773 Qz747 Qz470 Qzf06 Qz491 Qz100c Qze07 Qz100f Qz1010 Qz169c Qz1021 Qz169e Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz353 Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qz3c4 Qz3d0 Qz4b7 Qz4b8 Qz9cf Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz311 Qzd9c Qzde4 Qz16ac Qz16b2 Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16b1 Qz16b0 Qze Qz16ae Qz20e Qz12 Qz3d7 Qz16b4 Qz13bb Qz125b Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc6 Qz1e0 Qz1df Qz3da Qz90 Qz8f Qzcc2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7 Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79 Qz130d Qza35 Qza36 Qz7a6 Qz16b5 Qz83b Qz5ca Qz823 Qz820 Qz845 Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34 Qzcbc Qzcff Qzcfe Qz16b7 Qz16c3 Qz16c2 Qz16c1 Qz30b Qz30d Qz30e Qz16bf Qz3b1 Qz123 Qz16c0 Qz16c4 Qz16db Qz16da Qz16af Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect Qz16dc Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qz1697 Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fc Qz1011 Qz1be Qza0d Qz1bb Qz1b9 Qz7a8 Qzdeb Qzfe Qz1b8 Qz169d Qz428 Qz429 Qz170b Qz1706 Qz1705 Qz171b Qz1716 Qz170c Qz1709 Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf95 Qzf26 Qz1701 Qzf2b Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz1700 Qze02 Qz1728 Qz160a Qz1609 Qz163d Qz1633 Qz1631 Qz1638 Qz1636 Qz162b Qz1707 Qze32 Qz172b Qz15ea Qzdf4 Qz1612 Qz1613 Qz161c Qz15cf Qz161b Qz15da Qz15f2 Qz172e Qzf8d Qzf8f Qz123c Qzf8b Qz1730 Qz162f Qz1732 Qz1734 Qz172f Qz1615 Qz162e Qze35 Qz1738 Qz1736 Qz1739 Qz173a Qz1733 Qz1634 Qz162c Qz1629 Qz163a Qz173e Qz173f Qz1731 Qz1735 Qz817 Qz1741 Qz1742 Qz1744 Qz142d Qzdec Qz1737 Qze03 Qze2a Qze00 Qz1745 Qz1740 Qz173c Qz173b Qz15fd Qz84a Qz1747 Qz172c Qz172d Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1729 Qz281 Qz174a Qz17ce Qz17cd Qz174c Qz17d1 Qz489 Qz12dc Qz785 Qze14 Qze15 Qzdfe Qzee9 Qzeee Qzeef Qz4d0 Qz1025 Qzee8 Qz4d4 Qzeec Qz17d2 Qz2da Qz9f4 Qzd9e Qzda2 Qz19d Qz1c6 Qz258 Qzec Qz1205 Qz972 Qz19c Qzf9 Qz1ad Qz1208 Qz1ae Qz1e7 Qz1225 Qz1c4 Qz71e Qz171 Qz2c0 Qz1c9c Qz1c98 Qz1226 Qz1c9d Qz204b Qz192f SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz1037 Qzfd8 Qz1031 Qz1e4 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz1026 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz958 Qz1255 Qz1257 Qz1264 Qz1258 Qz1259 Qz13ba Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7 Qz204a Qz16c8 Qz1eb9 Qz1973 Qz2d9 Qz12a Qz1029 Qz2034 Qzda6 Qz190 Qz2035 Qz122d Qz204e Qz204f Qz2050 Qz2051 Qz2039 Qz2052 Qz2053 Qz1c45 Qz1c6b Qz2054 Qz2055 Qz49b Qz49c Qz2056 Qz2058 Qz2d7 Qz1af3 Qz1afd Qz2059 Qz2047 Qz2049 Qz1ebd Qzf4d Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf57 Qz310 Qz33f Qzf59 Qzf5a Qzf5d Qzf11 Qze73 Qzf60 Qz7f7 Qz87a Qz46a Qz205a Qze0d Qz487 Qz1a84 Qz1ea1 Qz1ea2 Qz1ea4 Qz1ee6 Qz1e56 Qz205b Qz13d2 Qz205e Qz205f Qz2061 Qz2038 Qz13b6 Qzf61 Qz350 Qzf5b Qz13b7 Qzf63 Qz364 Qz777 Qz775 Qzf62 Qz305 Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz339 Qz313 Qz33b Qz1d6 Qz82 Qz128 Qz37e Qz37f Qz2d4 Qz380 Qz471 Qz2d0 Qz18f Qz256 Qz255 Qz1de Qz473 Qz476 Qz478 Qz472 Qzf4e Qz475 Qz202 Qzb1 Qz2e8 Qz479 Qz47f Qz275 Qz482 Qz499 Qz47b Qz22 Qz481 Qz280 Qz47e Qz49d Qz95 Qz49e Qz49f Qz4a1 Qz4a9 Qz975 Qz4a4 Qz2062 Qz1a86 Qz976 Qz20 Qz4a2 Qz477 Qz1708 Qz2063 Qz960 Qz16f2 Qz2066 Qz13c8 Qz2067 Qz2065 Qz204c Qz2068 Qz1c6c Qz1e87 Qz795 Qz13db Qz344d Qz3450 Qz3451 Qz13e2 Qz4c6 Qz35c Qz363 Qz2759 Qz18e Qz1c6d Qz275a Qz1a82 Qz136 Qz13e1 Qz13e7 Qz275b Qz344c Qz3452 Qz2c98 Qz2d02 Qz2014 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz37d Qz13c3 Qz37c Qz13c4 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz1ba0 Qz3ba Qz197c Qz36b Qz78f Qz200a Qz1b4a Qz375 Qz1c62 Qz11bf Qzda3 Qzee1 Qz95c Qz1930 Qz312 Qz1b3c Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz787 Qz209e Qz2098 Qz2f9c Qz3049 Qz2f91 Qz2f99 Qz2fb3 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e Qz301f Qz20e8 Qz2744 Qz20f6 Qz20f5 Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1 Qz20bf Qzfa Qz1c19 Qz7cd Qz2083 Qz20d0 Qz120c Qzf33 Qz13e3 Qz1b2b Qz362 Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74 Qz1c2c Qz1c8c Qz1ce7 Qzf30 Qz2084 Qz1cb2 Qz1ce8 Qz20e4 Qz121b Qz11e9 Qz199c Qz207e Qz203 Qz1925 Qz774 Qz274d Qz1719 Qz2e78 Qz846 Qz31a4 Qz20eb Qz20b3 Qz304a Qz2018 Qz1feb Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a Qz2088 Qzfc2 Qz111c Qz13e8 Qz31a7 Qz31a8 Qz3453 Qz2f9a Qz1b7f Qzc93 Qz2007 Qz1fe0 Qz11c Qz2ed0 Qz2eb3 Qz19a5 Qz2e2e Qz19a3 Qz12f2 Qz2eee Qz87e Qz1308 Qz11d Qz1104 Qz783 Qz139 Qz2c8e Qz3024 Qz1fe7 Qz2e9a Qz2015 Qz0 Qz2fac Qz2fb4 Qz3476 Qz2f3c Qzbfd Qz3477 Qz1e47 Qz2dc7 Qz1e5c Qz2e6e Qz2e67 Qz348b Qz347d Qz3478 Qz2fc5 Qz376b Qz3454 Qz31a5 Qz780 Qz344b Qz376d Qz376e Qz376f Qz3770 Qz3771 Qz3772 Qz3773 Qz3774 Qz31a6 Qz376c Qz3775 Qz3776 Qz3777 Qz3784 Qz32e2 Qzfc5 Qz2ec3 Qz301e Qz1f62 Qz20af Qz20b0 Qzf1f Qz47c Qz190f Qz474 Qz200 Qz206 Qz207 Qz1923 Qz70 Qz2df Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz3060 Qz31f3 Qz3043 Qz3217 Qz2eae Qz30e1 Qz31ec Qz3218 Qz3052 Qz782 Qz18b3 Qz32bb Qz3020 Qz3292 Qz32da Qz31a2 Qz32e3 Qz208a Qz3067 Qz309f Qz1c5b Qz2ec2 Qz305f Qz1ae5 Qz30a1 Qz2ec7 Qz2ea5 Qz2dc Qz357 Qz1f71 Qz1b21 Qzeb Qz2ec5 Qz1b1f Qz13b8 Qz352 Qz1c01 Qz6f Qz274 Qz3789 Qz3788 Qz3785 Qz3215 Qz378a Qz33de Qz2ea6 Qz3216 Qz3213 Qz33e4 Qz33df Qz3212 Qz3206 Qz3040 Qz2ea1 Qz47d Qz331c Qz36a Qz31f0 Qz31f1 Qz3062 Qz1ba7 Qz2064 Qz33d Qzf5c Qzf4f Qz334e Qz3302 Qz32fb Qz3300 Qz30e2 Qz3310 BBCopy Qz2faa Qz3348 Qz334f Qz32ff Qz32e1 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qz338b Qz338c Qz13d6 Qz2ea4 Qz338d Qz365f Qz378b Qz378c Qz3541 Qz353f Qz353b Qz353c Qz19a8 Qz131a Qz2706 Qz3549 Qz31a3 Qz3050 Qz2db5 Qz18bb Qzd44 Qz2d86 Qz2115 Qzff3 Qz3449 Qz3117 Qz2e73.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.

Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz222e Qz2c78 Qz2a33 Qz2d87 Qz2208 Qz3455 Qz19bc Qz1864 Qz2d8a Qz19bf Qz2df0 Qz6c5 Qz2df1 Qz19ba Qzc94 Qz10f8 Qz1862 Qz2df4 Qz2df8 Qz19c0 Qz348c Qz2a32 Qz2de9 Qz19c3 Qz2dea Qz2df9 Qz348d Qz1755 Qz2005 Qz348a Qz3492 Qz3491 Qz3767 Qz1e33 Qz3768 Qz2c85 Qz3497 Qz378f Qz330e Qz3790 Qz3792 Qz3793 Qz1766 Qz3794 Qz3795 Qz3796 Qzf7a Qz9f1 Qz14a5 Qz1528 Qz151f Qz7f8 Qz1515 Qz144c Qz1537 Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qz144e Qz1f9a Qz7b2 Qz144a Qzd7a Qz84b Qzd8b Qz9a7 Qz14b5 Qz80b Qzd97 Qz9a8 Qz1501 Qze0f Qz9a9 Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz14b6 Qz1511 Qz1512 Qz13fb Qz146e Qz1516 Qzb1b Qza1 Qz1521 Qz1481 Qz1483 Qz1534 Qz15d5 Qz1454 Qz15df Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz348 Qz34b Qz5d4 Qz5d6 ProtectedGlobal Qz9b1 Qz34e Qz7ad Qz9c8 Qzc4 Qz50f Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz30f Qz306 Qz462 Qz9e1 Qz849 Qz7f3 Qz988 Qz9d8 Qz81f Qz9d9 Qzb0 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd60 Qzd72 Qzc44 Qzd73 Qzcef Qzd74 Qzd69 Qz5bd Qz80c Qza11 Qzdfb Qz465 Qz309 Qz1ee Qzd2d Qza07 Qzd5 Qze0e Qz1445 Qz36e7 Qz36e8 Qz36e9 Qz36ea Qz15dd Qz270d Qz2b80 Qz1446 Qz1567 Qz10c4 Qz29f6 Qz8a Qza2 Qz8e Qz2e9 Qz9c Qz19b Qz3cf Qzc0 Qz9d Qz7d8 Qz7d6 Qz7da Qz7d9 Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f Qz1c0 Qz1b6 Qz7f0 Qz7f2 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz382 Qz5c9 Qz7f6 Qz525 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz81e Qz83a Qz838 Qz82c Qz834 Qz143e Qz83c Qz143d Qz13f3 Qz19fa Qz1607 Qz197 Qz84f Qz11 Qz342 Qz2c1 Qzd02 Qza27 Qz17ec Qzd6e Qz14bb Qzdf9 Qz1f86 Qz5cd Qz1f8a Qz1492 Qz1493 Qz14a4 Qz1f94 Qz151a Qz157a Qz1f98 Qz10d5 Qz1750 Qz15ad Qz1710 Qz1f99 Qz1519 Qz1517 Qz1f92 Qz1455 Qz1f9c Qz1f93 Qzaff Qz1f9d Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz30c Qza14 Qza16 Qzd39 Qz1505 Qzd17 Qz822 Qz9c9 Qz459 Qzcfa Qzcf9 Qz1865 Qz3c6 Qz1306 Qz150d Qzd35 Qz9ab Qz9ca Qzd14 Qzc7 Qzd89 Qzd75 Qzd7f Qz1bd Qzdee Qzd6c Qzd71 Qz1f5c Qz1f58 Qz1866 Qzd16 Qz847 Qz8a6 Qz222d Qz9af Qz20f7 Qzd79 Qzd78 Qz8a5 Qz30ef Qz1857 Qz432 Qz30a Qz19be Qz1fdd Qz36ee Qzeba Qz9b0 Qz36ef Qz1564 Qz1583 Qz1f9b Qz36f8 Qz3700 Qze6a Qze6d Qz957 Qz3791 Qz1532 Qz1714 Qzd8a Qz36eb Qz36ec Qz36f7 Qz3701 Qz36e6 Qz3702 Qz3797 Qz3799 Qz379c Qz1fa9 Qz379d Qz30f1 Qz348e Qz14fe Qz1448 Qz1457 Qz150b Qz1459 Qz379e Qz3496 Qz2bb1 Qz18d0 Qz2c4 Qzd9f Qz17fa Qz379f Qz183e Qz184e Qz2ac3 Qz37a0 Qz37ba Qz37bb Qz37c1 Qz37c8 Qz37b9 Qz3943 Qz38cb Qz2ddd Qz32e0 Qz354d Qz2ad9 Qz3936 Qz1a5c.
Import panProps.
Import Qz370d Qz1514 Qz3713 Qz14f9 Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46 Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703 Qz370e Qz370f Qz1935 Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662 Qz33be Qz33bf Qz1a3e Qz1a4b Qz769 Qz2ada Qz33c0 Qz33c1 Qz145a Qz3710 Qz1a6f Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767 Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba Qz2713 Qz26a9 Qz2ab5 Qz33bb Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81 Qz370c Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721 Qz2ba9 Qz3570 Qz2bac Qz2baa Qz2b82 Qz14d4 Qz3542 Qz3544 Qz3392 Qz356d Qz3569 Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz3753 Qz374e Qz3750 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz2b81 Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz2bc2 Qz2ba6 Qz357d Qz2bae Qz21cc Qz209 Qz63c Qz1839 Qz3705 Qz2b8d Qz26c5 Qz33a4 Qz2b98 Qzc42 Qz2ab8 Qz317a Qz3169 Qz96 Qz33a5 Qz3161 Qz315e Qz3160 Qz2a34 Qz315f Qza0c Qz3306 Qz18ca Qzf20 Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz166b Qz848 Qz84d Qz33c6 Qz3174 Qz30f0 Qz33c7 Qz317b Qz2b8e Qz33c2 Qz3711 Qz3704 Qz3712 Qz1513 Qz248 Qz3757.

Import Qz143c Qz3758 Qz3759 Qz375d Qz3743 Qz2ac1 Qz15d3 Qz116e Qz19c8 Qz3744 Qz3747 Qz45f Qz9e8 Qz3b8a Qz3b8b Qz3b8e Qz3b79 Qz3d79 Qz3d7a Qz3b8d Qz270b Qz114b Qz394b Qz394a Qz37db Qz37d9 Qz37b8 Qz1f70 Qzcfb Qz114a Qz3945.
Import Qz3d7b.OpusSystemCutRun.
Import Qz3d7b.OpusSystemCutLate.
Import Qz3d7b.OpusSystemCutExtTarget.
Import Qz3d7b.OpusSystemCutEntry.
Import Qz3541 Qz353f Qz353c Qz353b Qz338d Qz2bac Qz2baa Qz3543 Qz2b8d Qz1566 Qz3544 Qz33a4 Qz3545 Qz3350 Qz3391 Qz19cd Qz26c5 Qz118b Qz1775 Qz848 Qz3546 Qz316f Qz70 Qz3547 Qzf20 Qz2ea5 Qz81c Qzf58 Qz166b Qz3309 Qz3548 Qz33d8 Qz33d7 Qz33c9 Qz33ca Qz2ef Qz316a Qz3169 Qz3353 Qz12c Qz2bbe Qz1480 Qz2bae Qz2ba7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qz145a Qz1ef8 Qz3549 Qz354a Qz2706 Qzd80 Qz1cd5 Qz26ad Qz13fc Qz13fa Qzd77 Qzf1f Qzd Qzb Qz190f Qz150d Qzcfb Qz45f Qzd7d Qz45e Qz96 Qz207 Qzd9f Qz26 Qz30c Qzcfa Qz19d2 Qz184e Qzd02 Qz1e Qz95b Qz2c4 Qze13 Qz9f8 Qz2df Qz18e9 Qz7ca Qz1928 Qzda3 Qz1dd Qz1d0 Qza0 Qz10f8 Qz30f0 Qz354b Qz354c Qz33dd Qz33c7 Qz354d Qz3175 Qz3302 Qz3174 Qz32e0 Qz3050 Qz3052 Qz2db5 Qz18bb Qzd8c Qz1e33 Qz312 Qz34c Qz782 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qza01 Qz114b Qz1583 Qz1f70 Qz15af Qz7b1 Qz2ddd Qz7b0 Qz114a Qz18b3 Qz1567 Qz3757 Qz3759 Qz37b9 Qz270b Qz9b Qz3392 Qz3576 Qz3569 Qz3570 Qz3575 Qz3357 Qz2bb2 Qz2e75 Qz3354 Qz1a70 Qz357e Qz3584 Qz3585 Qz2bab Qz13d6 Qz3589 Qz357f Qz3582 Qz357c Qz317b Qz1a40 Qz3566 Qz2b8e Qz2bc2 Qz3307 Qz1a0 Qz3590 Qz358f Qz3556 Qz19a8 Qz21cc Qz116e Qz2bc3 Qz3704 Qz3705 Qz370a Qz3755 Qz3756 Qz38c3 Qz37a2 Qz37a3 Qz37a4 Qz38c4 Qz38c8 Qz1459 Qz30e3 Qz1839 Qz317a Qz1a4a Qz38c9 Qz351 Qz509 Qz2be Qzcf0 Qz50f Qz19a7 Qzd44 Qz19b9 Qz18c0 Qz358d Qz38ca Qz38cb Qz3944 Qz3943 Qz3760 Qz37a0 Qz2ac3 Qz3d7a Qz3945.
Import Qz3d7b.OpusSystemCutRun.
Import Qz3d7b.OpusSystemCutLate.
Import Qz3d7b.OpusSystemCutBind.
Import Qz3d7f.OpusSystemCutAreaPublication.
Import Qz3d80.OpusSystemCutLaterReady.
Import Qz3d81.OpusSystemCutHistoryDriverTables.
Import Qz3d81.OpusSystemCutHistoryLaunchHeap.
Import Qz351.
Import panLang.
Import Qz2a36 Qz1684 Qz1a4a Qzcef Qz1953 Qz1a47 Qz166d Qz1a40 Qz26c9 Qz265b.
Import Qz3d81.OpusSystemCutFirstScan.
Import Qz3d81.OpusSystemCutFirstSeed.
Import Qz3d81.OpusSystemCutFirstMark.
Import Qz3d7b.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz3ff1 Qz19c5.
Local Definition scratchStart:N:=2952790016.
Theorem first_outer_empty input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached Qz15.entry_call start beacon_call_site beacon ->has_word beacon(strlit "pl")pl ->
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction) sys ->
unpaired_releases_from Qz15.entry_call start high ->saved_pair_words Qz15.entry_call start high ->lower<=clock fin ->
later_run (function_body guestFn_process_unchecked_system_transaction) sys ret fin ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->w2n cell+8<=w2n bs ->
system_launch_operand sys ->
payment_seeds start high ->linked_block_index sys bs ->
history_read_seed sys (bounded_reads (outside_cache sys)) ->
(forall w q,live_cache sys w q ->forall c l,instance_segments q c l ->w2n c+l<=w2n bs) ->
initial_block_tables sys bs ->sourceBase<=w2n lo0 ->
(forall key,FLOOKUP(globals sys)builder_key=Some(ValWord key) ->initialized_builder_tables sys lo0 key builder_rows) ->
exists en,reached body sys system_incorporate_then_mark en /\Qz2a35.block_outer_empty en bs.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)builder_key=Some(ValWord key) ->forall w q,live_cache sys w q ->cache_buffer_order bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(later_run_clock _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(path_clock_bound _ _ _ _ Hist);lia).
pose proof(beacon_payload_digits input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached Qz15.entry_call start output_init out /\has_word out(strlit "pl")pl /\
reached output_init out (function_body guestFn_process_unchecked_system_transaction) sys).
{ destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o & Visit & Path).
exists o;split;[exact Visit|split].
- pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold has_word in *;rewrite <-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ Path) Hist). }
destruct ToOut as(out & Out & PLName & To).
destruct(initialized_beacon_spans input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)
as(pl0 & _ & _ & _ & _ & Nib & Sponge & Pl0 & _).
unfold has_word in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as <-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
destruct(history_entry_live start sys bs arr Map (Qz45f.declaration_base _ _ _ D) Root Cache)as(v & prev & OldCache).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
assert(SpongeBs:w2n sponge_frontier<=w2n bs).
{ pose proof Prior as((_ & _ & PlBound & _) & _);lia. }
destruct(history_driver_tables_later input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)
as(after & launch & launched & child & head & before & mark & reservation & tx & log & buf & dir & floor & msg & fence & first & stop &
Log & Tail & Msg & At & Call & Active & Quiet & Group & Head & Seen & Output & Inc & Geometry & Room & Size & Tables & Catalog & (WarmHead & Reg) & Stack & Empty & Link & Recipient & Links & (ready & AtReady & HeadRows & HeadKeep & Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in *.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(history_launch_heap_later input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,heap_ptr_at sys h ->w2n h<=w2n tx).
{ intros h H;unfold heap_ptr_at in HP,H;rewrite HP in H;injection H as <-;lia. }
destruct(later_ready_links_later input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks & PreparedRows).
destruct(PreparedRows tx HP)as(Seed & PreTargets).
pose proof(account_snapshot_trans sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_ & L1 & L2 & _);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->owns_kept(instance_segments q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L & Size0 & End0).
exact(eq_trans(HeadKeep b len x ltac:(lia) Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns (n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Sz & Top & _).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(history_target_seed head bs msg owns Link Recipient Fit Area)as(Query & Initial & Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros x len H;now left).
assert(KeyDir:w2n(block_key_address bs)+52<=w2n dir).
{ pose proof Catalog as(_ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey [Lo BoundTx] KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs & _ & PL & _) & (idx & h & key & j & block & tab & _ & Sk & J & Cap & _ & KeyEnd & LogEnd & BoArr & _) & _).
destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Addr).
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Addr in Sk;injection Sk as <-.
rewrite Log in J;injection J as <-.
assert(Journal:forall x,reached driver head frame_loop x ->creation_journal_names x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To (reached_trans _ _ _ _ _ _ Tail
(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(fixed_journal_pair start out x sys _ _ (proj1 Map) Out Path To)as(Name & Capacity).
unfold creation_journal_names;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_ & _ & _ & _ & (_ & Name & _) & _).
destruct(later_directory_order input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia) U0 P0
(reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head)) Name BufKey)as(DirBuf & IndexBound).
assert(OldIndex:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd & _);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(reusable_segment_above_address sys hp ix b len (fresh_instance_is_reusable sys hp ix I) Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(block_key_address bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)builder_key=Some(ValWord buf)).
{ rewrite(system_builder_key_frame sys before _ (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root) Seen);exact BufKey. }
pose proof Cache as(_ & _ & _ & _ & (_ & _ & _ & nib & K & _) & _).
assert(Nibble:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)reservation stop).
assert(Words:forall a,system_early_catalog_cells pl bo a ->index_scan_word region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & R & W).
assert(Cover:exists p len,region p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n sponge_frontier)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=prior_reservation sys bs tx arr owns).
pose proof(reserve_prior_targets sys head bs tx arr msg fence first owns ltac:(lia) SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(seed_owned_runtime_tables head bs tx msg fence first protected FullGroup)
(proj2 Reg)) Caller) Stack)as FullInit.
assert(Extend:forall q,owned_query 20 owns q ->owned_query 20 protected q).
{ intros q (FitQ & R);split;[exact FitQ|intros a X].
destruct(R a X)as(b & len & O & InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:balance_target_owned protected head).
{ intros ev Act;destruct(Target ev Act)as(pm & tgt & Size0 & L1 & L2 & Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached Qz15.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:creation_journal_bounds bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(history_payment_publication_area_later input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low (fun b len R=>or_introl(Sub b len R)) Journal
(fun q Eq=>Extend q(Query q Eq)) Initial Links Empty FullInit (or_introl Own) Room FullTarget AreaEntry BufOrder
(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>
history_handler_sites bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead
(history_tstore_handler bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl (fun b len R=>IncWide b len(or_introl R)) Room JBounds Journal
(history_log_handler bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0
(history_balance_handler bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D
(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))
U0 P0 Nib Sponge Low JBounds eq_refl Room (fun b len R=>IncWide b len(or_introl R))
(extend_root_query head msg owns wide Query (fun b len R=>IncWide b len(or_introl R))))))) KeyEnd Seen Output Size)
as(tailfin & x & TailRun & PrefixX & OnX & TimeX & PastX & _ & _ & (PassX & RootRows & (OldSegment & TxFields) & LiveX & PriorLoop) & Entry & Bands & Move & Fit & Source & Published & Iterator & FinishWarm & PacketBefore & Layout & Limits & AtArea & BuilderBound).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _).
assert(Base:base_addr start=n2w sourceBase)by exact(Qz45f.declaration_base _ _ _ D).
assert(Min:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Ord:storage_key_order bs tx)by(unfold storage_key_order;lia).
pose proof(account_snapshot_trans sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(publication_account_snapshot tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:high_target_words sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early & SizeC & EndC).
refine(eq_trans _ (eq_trans(OldSegment c len a ltac:(lia) SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_ & _ & _ & Write & _).
apply Write;intros i Off Alias;subst a;unfold contained_word in Inside.
rewrite frame_slot_offset in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(path_code _ _ (proj1 Map) _ _ Root)as CodeSys.
pose proof(account_snapshot_trans sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(initial_rows_ready sys bs BaseBs InitBlock)as(old0 & Rows0 & Ready0).
destruct(initial_outer_seed sys bs arr BaseBs InitBlock)as(Based0 & tab0 & (Slot0 & Zero0 & _)).
assert(OuterEmpty:Qz2a35.block_outer_empty before bs).
{ refine(snapshot_outer_empty sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as <-;exact Zero0. }
exists before;exact(conj Seen OuterEmpty).
Qed.
End Qz4093.

Module Qz4094.




Import Classical.
Import Ast HostMemory.

Import Qz318d Qz31c0 Qz1148 Qzc9d Qzca8 Qz3ce Qzd0b Qz385a Qz1757 Qz14c0 Qz17f6 Qz17f7 Qz17f8 Qz1006 Qz78e Qz17fc Qzd6a Qz17fb Qz17fd Qz180e Qz37e0 Qz10d8 Qz1059 Qz108e Qzc97 Qz105a Qz1068 Qz10fc Qz1108 Qz1109 Qz10d9 Qz3d5 Qz10e5 Qz10f2 Qz1b5c Qz1005 Qz1003 Qz10e9 Qz1105 Qz1106 Qz1b60 Qz1b61 Qz1b62 Qz110a Qz108b Qz10ff Qz10e2 Qz174f Qze82 Qz1b63 Qz1b64 Qz10b2 Qz10ae Qz1004 Qz1b65 Qz1b6d Qz1b6c Qz14dd Qz1b6e Qz2fc Qz5f2 Qz1b6f Qz1b73 Qz2dd2 Qz2dd1 Qz1b1c Qz2dd4 Qz185d Qz2dd7 Qz2dd8 Qz17f3 Qz2dd9 Qz1b75 Qz2dda Qz185b Qzfff Qz1b74 Qz1b72 Qz2ddb Qz10c3 Qz1b70 Qz2de0 Qz36dd Qz36de Qz17fe Qz36df Qz36e0 Qz2dd3 Qz1b71 Qz228e Qz1a72 Qz1908 Qz1909 Qz118a Qz37f2 Qz347b Qz3480 Qz349a Qz3479 Qz18d2 Qz1ec9 Qz1188 Qz2586 Qz385f Qz385b Qz37f3 Qz1e8d Qz3860 Qz37f5 Qz1ccd Qz2361 Qz2360 Qz2355 Qzeca Qz205c Qz17b6 Qz37f0 Qz3861 Qz3863 Qz10bb Qz3487 Qz3865 Qz3864 Qz3868 Qz386b ReceiptHistoryRelocationStep Qz3410 ReceiptHistoryCoveredDestroy Qz17ca Qz223c Qz1a71 Qz1ac2 Qz118f Qz303e Qz3208 Qz3209 Qz303d Qz2dab Qz18d5 Qz22cc Qz18b7 Qz1a8b Qz3326 Qz2cb2 Qz190b Qz17be Qz2d9d Qz3328 Qz1a8a Qz3329 Qz2da0 Qz2da1 Qz34c8 Qz33e1 Qz33e2 Qz386d Qz386f Qz3870 Qz37e1 Qz37e2 Qz3857 Qz3769 Qz3488 Qz10ba Qz3858 Qz3859 Qz36d8 Qz36d2 Qz3593 Qz1758 Qz36db Qz10b0 Qz10b4 Qz2dcb Qz36d9 Qz185c Qz1859 Qz10ce Qz10d3 Qz36d7 Qz1856 Qz3871 Qz347a.

Import Qz3872 Qz3873 Qz2790 Qz1834 Qz10be Qz1dcb Qz1a5f Qz45b Qz3874 Qz349c Qz30ee Qz30ea Qz18b2 Qz2d8e Qz320a Qz18c8 Qz2d8d Qz2d8b Qz2004 Qz1e3d Qz1e3c Qz2de5 Qz349d Qz190e Qz31cf Qz31d6 Qz2e71 Qz30e8 Qz2e70 Qz31ea Qz186a Qz2d81 Qz2d83 Qz1e3a Qz2de4 Qz3489 Qz3499 Qz2ded Qz1869 Qz18c4 Qz35ba Qz3875 Qz3876 Qz30e7 Qz3877 Qz3880 Qz2d8c Qz3881 Qz3882 Qz3884 Qz388a Qz388b Qz193d.
Import SourceSemantics.
Import finite_map.
Import Qz89a Qz13ef Qz13f0 Qz2bf Qz1430 Qz10c5 Qz14e4 Qz15fe Qz1601 Qz1602 Qz1603 Qz1604 Qz15fc Qz1605 Qz1606 Qz82b Qze24 Qz142f Qz1000 Qz1002 Qz15ff Qz13f6 Qz14df Qz14c3 Qz5b4 Qz1600 Qz1434 Qz7e7 Qz1539 Qz825 Qz827 Qz829 Qz160c Qz160d Qzf12 Qz1610 Qz19e Qz1b5 Qz175 Qz199 Qz1b7 Qz1bc Qz1bf Qz511 Qz512 Qz513 Qz53f Qz53d Qz540 Qz546 Qz54c Qz55a Qz53e Qz5b1 Qz522 Qz515 Qz538 Qz53c Qz541 Qz55c Qz55d Qz55e Qz55f Qz560 Qz56f Qz564 Qz566 Qz568 Qz569 Qz5a2 Qz598 Qz5a6 Qz57c Qz592 Qz587 Qz582 Qze37 Qze38 Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af Qze44 Qze36 Qze45 Qze1c Qze47 Qz5b2 Qze48 Qz523 Qz524 Qz562 Qze46 Qze49 Qze1b Qz510 Qz192 Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab Qz1aa Qz52c Qza10 Qza0e Qza13 Qze19 Qzd90 Qze1a Qze1e Qz318 Qze3a Qzdbe Qze3b Qze42 Qze43 Qze4a Qz5b3 Qz5b6 Qze4b Qze34 Qze4c Qze4d Qz583 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a Qze4e Qze29 Qze4f Qz160f Qz15fb Qz59a Qz1b0 Qz1c3 Qz5a0 Qz5a1 Qz534 Qze51 Qz15fa Qze50 Qz15f7 Qze25 Qze2c Qze1f Qze2d Qze2e Qze2f Qze33 Qze52 Qz15f5 Qz15f6 Qz165f Qz1660 Qz821 Qz837 Qz804 Qz970 Qza2d Qz10c1 Qz13f1 Qz13f2 Qz1431 Qz1435 Qz1436 Qz1432 Qz1433 Qz1437 Qz1439 Qz7d3 Qz7f9 Qz7fa Qz7fe Qz1663 Qz1664 Qz143b Qz13f4 Qz170 Qz7ff Qz824 Qz800 Qz826 Qz828 Qz93 Qz82a Qz1667 Qz1668 Qz166a Qzcec Qzced Qzcee Qz5bc Qz144b Qzd8d Qz1503 Qz152f Qz13f7 Qzf08 Qz13f8 Qz13f9 Qz498 Qz146d Qz14b8 Qz152d Qz152e Qz14b9 Qz1471 Qz145b Qz146c Qz1469 Qz1472 Qz145c Qzd0c Qze6c Qz8b Qzaa Qz1c Qzbc Qzc6 Qzae Qzb7 Qzcc Qzc3 Qzac Qz88 Qz94 Qzcd Qzce Qzd1 Qzb6 Qzb5 Qzd3 Qzab Qz665 Qz5c6 Qza04 Qza05 Qza06 Qza08 Qza0a Qza0b Qze12 Qz146b Qz146a Qz13ec Qz1470 Qz1462 Qz1461 Qz1466 Qz1467 Qz13ed Qz1468 Qzffb Qze59 Qze5d Qz9a2 Qze5e Qze61 Qze65 Qze62 Qz193 Qz194 Qz1a7 Qz196 Qz1a8 Qz1a9 Qz526 Qz530 Qz757 Qz761 Qz75e Qz762 Qz763 Qz764 Qz766 Qz52d Qz765 Qz529 Qz76a Qz76b Qz76c Qz772 Qzd8e Qz76f Qz768 Qzd8f Qzd91 Qzd92 Qz76d Qz770 Qzd95 Qzd94 Qzd96 Qze20 Qze22 Qze23 Qzdba Qzdb4 Qzdad Qzdb0 Qze26 Qz758 Qze27 Qze28 Qze31 Qzc96 Qz10db Qzc92 Qz10dc Qzce6 Qz10f7 Qz166c Qz166d Qz166e Qz1670 Qz1672 Qz166f Qz1673 Qz9be Qz1313 Qzcae Qzcaa Qzc77 Qz1675 Qz1677 Qz1676 Qz1678 Qz1679 Qz167a Qz167c Qz167b Qz147f Qz167d Qz167e Qz167f Qz1680.
Import words alignment.
Import Qz19f9 Qz160e Qz1669 Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz356c Qz3576 Qz3566 Qz3755 Qz3756.
Import Base.
Import Qz1a44 Qz1568 Qz1a22 Qz1a19 Qz1a38 Qz1a3b Qz1a16 Qz1a18 Qz2adb Qz1997 Qz1949 Qz1a59 Qz176e Qz1682 Qz1681 Qz1683 Qz1953 Qz2adc Qz2a35 Qz1a58 Qz15aa Qz349f Qz17ea Qz34a5 Qz34a8 Qz34a9 Qz37d8 Qz3763 Qz37cb Qz37d7 Qz34a0 Qz34b3 Qz15ac Qz112f Qz131b Qz1301 Qze77 Qze7a Qze7c Qze86 Qze89 Qze9f Qzea2 Qzea4 Qze92 Qzece Qzed2 Qzedb Qz1160 Qz175b Qz115f Qz115c Qz115d Qz873 Qz175a Qz15a0 Qzedc Qz175c Qz175d Qz175e Qze8d Qzdea Qze94 Qzedf Qzb05 Qzf1e Qz175f Qz1760 Qz1761 Qz1762 Qz1579 Qz1585 Qz156e Qz1777 Qz1779 Qz1789 Qz178a Qz178b Qz12e4 Qz27d Qz1790 Qz17d9 Qz17da Qz17db Qz17dc Qz17e0 Qz17e1 Qz1153 Qz1154 Qzb15 Qzb16 Qz17e2 Qzd6 Qz344 Qz346 Qz347 Qz34a Qz86e Qz9ea Qz373 Qz86f Qze0b Qzf66 Qzea0 Qz17e3 Qz1eb Qz9dc Qz9e3 Qz5dc Qze8b Qz9d7 Qzb12 Qz9e7 Qz9e9 Qzcfc Qza03 Qzcf4 Qzafd Qzd03 Qzd07 Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13 Qzd01 Qzd1b Qz17e9 Qzea1 Qz50d Qzd2 Qz86b Qz86d Qz86c Qz5ed Qze87 Qze88 Qz89f Qz9ae Qzaf9 Qzafa Qzafc Qz9cd Qz989 Qzb01 Qz9db Qzb13 Qzb14 Qz5f7 Qz508 Qz641 Qzb00 Qzb1a Qzd05 Qzcf3 Qze7f Qz8e7 Qz5ce Qz5cf Qz5cc Qz79e Qz507 Qz1f2 Qzc8 Qz1f0 Qz1f4 Qz3cd Qz50b Qz50c Qz50e Qzd15 Qz9a4 Qz839 Qz81a Qz9a5 Qzd76 Qzd7e Qzcf2 Qzcf5 Qzcf6 Qz1ef8 Qze7e Qz1314 Qz1813 Qz311a Qz3122 Qze7d Qze80 Qze81 Qzd7c Qze75 Qzd1a Qzd0e Qze7b Qze85 Qzcf7 Qzafb Qze79 Qz3121 Qz3123 Qz17f0 Qz1f0d Qz17ee Qz3125 Qz3126 Qz312e Qz1cdf Qze8c Qzdaa Qze9e Qzed1 Qz324 Qzed0 Qz3124 Qzea3 Qze8f Qzedd Qz312f Qz3130 Qz3131 Qz3137 Qzee6 Qz2657 Qzeb1 Qz3127 Qz264b Qz1f0b Qz1990 Qz313b Qz3138 Qz313c Qz3141 Qz3142 Qz3143 Qz17e8 Qz17ed Qz114c Qz150a Qz2649 Qz3144 Qz17eb Qz334a Qz3390 Qz3349 Qz332e Qz3391 Qz3350 Qz316f Qz33d8 Qz33d7 Qz33d6 Qz33c9 Qz33ca Qz3351 Qz33db Qz33da Qz33d5 Qz33d4 Qz33d2 Qz33d1 Qz33d0 Qz33ce Qz33cf Qz33cd Qz31d1 Qz33dc Qz1966 Qz33dd Qz1f73 Qz335e Qz315a Qz33e8 Qz33e5 Qz33e6 Qz33e7 Qz33eb Qz3403 Qz331f Qz340a Qz334d Qz3405 Qz3327 Qz340b Qz3423 Qz3422 Qz342d Qz3436 Qz3447 Qz3358 Qz3360 Qz3305 Qz335c Qz3448 Qz338e Qz32f9 Qz3301 Qz3303 Qz3158 Qz3019 Qz3016 Qz2429 Qz1230 Qz1b33 Qz5dd Qz3bb Qzec0 Qz4af Qz1f77 Qz1c65 Qzf68 Qz1ee9 Qz1eea Qz1b3f Qz876 Qze6e Qz1ac0 Qz1ed1 Qz1ed4 Qz1ed6 Qz1eda Qz1191 Qz1197 Qz1ede Qz1abb Qz1ee2 Qz1ee3 Qz1ee4 Qz12ca Qz118d Qz95e Qz1c61 Qz1b4d Qz1b49 Qz1b4c Qz1c63 Qz1c5e Qz4bc Qz1cb8 Qz2011 Qz16d1 Qz1b85 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz1b97 Qz200b Qz200c Qz200d Qz200e Qz200f Qz1b34 Qz1b83 Qz11c0 Qz11c3 Qz11c5 Qz11c6 Qz1c81 Qzf1a Qz13d9 Qz13da Qz13e6 Qz13ff Qz1400 Qz983 Qz1239 Qz6f7 Qz6e7 Qz6df Qz369 Qz6e8 Qz1c74 Qz1c75 Qz1c76 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e Qz1c80 Qz1fe8 Qz191c Qz1ffb Qz1ffc Qz2016 Qz1eeb Qz1ff1 Qz1ff2 Qz1ff3 Qz1fef Qz130b Qz2017 Qz1ca6 Qz1b40 Qz1b3d Qz861 Qz85a Qz85e Qz85c Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz7a4 Qz13cc Qz85b Qz85f Qz860 Qz1fe9 Qz1ff0 Qz760 Qz13e4 Qz14 Qz7b Qz7c Qz13 Qz1f Qzee Qz25 Qz71 Qz73 Qz8d Qz84 Qz122 Qz127 Qz117 Qz121d Qz1219 Qzf0d Qz1218 Qz121f Qz488 Qz1221 Qz4a6 Qz1222 Qz1ae2 Qz1ade Qz1ae0 Qz1aec Qz171d Qz4ff Qz423 Qz1ba Qz277 Qz278 Qz982 Qz27b Qz4fe Qze08 Qze09 Qzdac Qzdab Qze06 Qze0a Qze05 Qz4f7 Qze0c Qzddc Qzdd4 Qzf0c Qzf14 Qzf64 Qzf65 Qzf67 Qza0f Qzf74 Qzf73 Qzf77 Qzf78 Qzf75 Qzf7b Qzf7f Qz986 Qz490 Qzf7d Qzf69 Qz279 Qzf80 Qzf81 Qzf83 Qzf85 Qzf9d Qzf9e Qzfa9 Qzfac Qzfae Qzfb4 Qz1b7d Qz233 Qz246 Qz268 Qz26c Qz26a Qz26e Qz26d Qz26f Qz270 Qz262 Qz264 Qz271 Qz272 Qz299 Qz29a Qz29b Qz2a0 Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab Qz2b6 Qz2b7 Qz2ad Qz2ac Qz144 Qz29d Qz116 Qz2c5 Qz1fc Qz285 Qz298 Qzfc Qzbf Qz368 Qz119 Qz145 Qz18d Qz104 Qz379 Qz871 Qz872 Qzefd Qz129 Qz13a Qza8 Qz1da Qz162 MessageFields Qz25b Qz25f Qz10f9 Qz1149 Qz10fa Qz1159 Qzd4 Qz1e9 Qz1fe Qzfc3 Qz1237 Qz205 Qz2019 Qz11c1 Qz1bf1 Qz1c70 Qz1c04 Qz1bfd Qz1c17 Qz1c0f Qz1c1d Qz1c1a Qz1401 Qz140f Qz1416 Qz201a Qz1bf2 Qz1c84 Qz1c83 Qz201b Qz1910 Qz1911 Qz1412 Qz1914 Qzef1 Qz1410 Qz1918 Qz1919 Qz17aa Qz1c05 Qz1ba8 Qz1b30 Qz1b27 Qzf17 Qz504 Qz500 Qz6f3 Qzf18 Qz506 Qz6eb Qz6ec Qz6f5 Qzf1b Qzf1c Qzf1d Qz1c82 Qz1c73 Qz201e Qz2020 Qz1417 Qz2022 Qz2024 Qz2026 Qz2029 Qz202b Qz202c Qz202d Qz1cb1 Qz1c85 Qz1c22 Qz1c2b Qz6de Qz10b3 Qz13b4 Qz13b9 Qzf5f Qzf5e Qz47a Qz4fb Qz4f9 Qz4ce Qz4c9 Qz4cf Qz4cd Qz4cc Qz1192 Qz2085 Qz2069 Qz2086 Qz95f Qz878 Qz13c2 Qz2d1 Qz2ce Qz2bb Qz25c Qz97c Qz1b08 Qz2cb Qz978 Qz979 Qz2cc Qz1b09 Qzda5 Qz97b Qz977 Qz2dd Qz2d6 Qz165 Qz164 Qz356 Qz2e5 Qz2d3 Qz358 Qz359 Qz2e7 Qz35a Qz35b Qz2db Qz366 Qz36c Qz376 Qz374 Qz37a Qz786 Qz37b Qz781 Qz951 Qz78a Qz967 Qz1ad3 Qz1ad2 Qz1ad4 Qz2cd Qz2c6 Qz1b0b Qz1b0a Qz1b0c Qz1acb Qz1b01 Qz1b0e Qz1af5 Qz97d Qz97a Qz1b14 Qz1af1 Qz1b19 Qzf34 Qzf37 Qzf76 Qz13d7 Qz13d8 Qz13de Qz13df Qz13dd Qz13d4 Qz13dc Qz13e0 Qz965 Qz981 Qz33c Qz204d Qz13d3 Qz1b80 Qz1c6e Qz1b7e Qz122f Qz2087 Qz1721 Qz97f Qz1ae4 Qz973 Qz120a Qz1227 Qz197a Qz1ae1 Qz143a Qz980 Qz1c6a Qz2344 Qz1a6c Qz1f69 Qz276d Qz2478 Qz250f Qz1adf Qz1aeb Qz122c Qz276e Qz1af0 Qz277d Qz1b0d Qz1b15 Qz1b10 Qz1acd Qz1add Qz1b11 Qz1212 Qz1b16 Qz1b17 Qz1b1a Qz1af6 Qz1c46 Qz2057 Qz496 Qz1c72 Qz21dd Qz1fea Qzf24 Qze66 Qz1d8b Qz1d9b Qz1cc8 Qz1cb5 Qz1d8c Qz20ee Qz116b Qz116d Qz1c00 Qz1d9a Qz20c6 Qz20e7 Qz1418 Qz1414 Qz1915 Qz1d91 Qz1bc3 Qz20e3 Qzf7e Qz1c2f Qz11f0 Qzf84 Qz962 Qz1e5 Qz11be Qze93 Qz11a8 Qz2fae Qz1f44 Qz1f40 Qz1f46 Qz1170 Qzf2c Qz1a87 Qz1d85 Qz2e8d Qz1cd0 Qz13eb Qz1d87 Qz1f41 Qz2e8a Qz1ced Qz20ed Qz20ef Qz1d88 Qz2faf Qz276b Qz3367 Qz1c02 Qz2013 Qz1c78 Qz2ead Qz1c06 Qz2fb0 Qz2fad Qz20f0 Qz344a Qz277a Qz4c0 Qz1bf5 Qz203d Qz4ab Qz2772 Qz754 Qz4a7 Qz247c Qz2773 Qz201 Qz35d Qz360 Qz9ec Qz950 Qz9f0 Qz9f2 Qz9eb Qz349 Qzd9a Qz34c Qzdde Qzddf Qzde0 Qzde1 Qz791 Qzde2 Qzde3 Qz79d Qzb17 Qz9ad Qzde5 Qzde6 Qzde7 Qz79a Qzd9d Qz10f Qzde8 Qzde9 Qz9aa Qz105 Qze96 Qz7a1 Qz918 Qz13b Qze97 Qze98 Qz5c2 Qz5c0 Qz12b Qzdfd Qze99 Qzf25 Qz247d Qz4a3 Qz344e Qz1a89 Qz344f Qz1a85 Qz203c Qz27c Qz1a88 Qz1ea8 Qz1ea9 Qz2481 Qz277f Qz2774 Qz2775 Qz378 Qz49a Qz276f Qz2770 Qz2479 Qz2487 Qz250d Qz231f Qz1f6a Qz1b20 Qz120e Qz121e Qz206e Qz497 Qz1aff Qz1b0f Qz3336 Qz3337 Qz3335 Qz333a Qz1207 Qz1ae7 Qz122e Qz4a5 Qz2343 Qz277e Qz2771 Qz333b Qz247a Qz3090 Qz202f Qz2483 Qz2480 Qz1a70 Qz1f6b Qz3338 Qz3069 Qz3322 Qz3084 Qz3087 Qz23b2 Qz306a Qz247e Qz307e Qz2ec8 Qz1be4 Qz1be5 Qz1d9f Qz1d9c Qz17cf Qz1974 Qz1936 Qz13fd Qz1983 Qz1982 Qz1793 Qz191 Qzd93 Qzdd1 Qz1976 Qz1984 Qz1985 Qz1c41 Qz1c44 Qz1c42 Qz1c43 Qz9f5 Qz9f6 Qzda1 Qz964 Qzf15 Qzf16 Qz2de Qzf55 Qz178c Qz480 Qz143 Qz18c0 Qz1980 Qz203b Qz1972 Qz1929 Qz1971 Qz196f Qz196e.

Import Qz197b Qz1b51 Qz2045 Qz2046 Qz1977 Qz1720 Qz1b52 Qz1b56 Qz1975 Qz17d0 Qz1248 Qz16c9 Qz2048 Qz1ebb Qz1970 Qz1ebc Qz1c9b Qz1223 Qz101 Qz1eba Qz165e Qz5d7 Qz463 Qz633 Qz168e Qze04 Qzd8c Qzee7 Qz361 Qz4d6 Qzeeb Qzeed Qzef3 Qzef4 Qzef0 Qzef2 Qzfe0 Qzf36 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3 Qz1256 Qz1053 Qz14c9 Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz1022 Qz168b Qz852 Qz98a Qz862 Qz987 Qz640 Qz163 Qzff4 Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz9f3 Qzd24 Qz993 Qz858 Qz5ec Qz7cf Qz345 Qzd28 Qzff9 Qz5d1 Qz7d0 Qz7d1 Qz341 Qz969 Qz850 Qz7ae Qz1009 Qz1008 Qz100a Qz5cb Qz647 Qzd25 Qzff5 Qz1007 Qzffa Qzd9 Qz166 Qz1d7 Qz98 Qz3eb Qz1d8 Qz789 Qz954 Qz9c5 Qzef5 Qz955 Qzefb Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz25d Qz327 Qzfb9 Qzfe9 Qz100b Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz1518 Qzc41 Qz157f Qz157e Qz1150 Qzd04 Qzd6b Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1559 Qz155b Qzdf8 Qzdfa Qz1485 Qz155a Qzebc Qzf46 Qz1576 Qz15b1 Qzdfc Qzebb Qz15b2 Qz1580 Qz15b3 Qze76 Qz169f Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1 Qz16a2 Qz1696 Qz16a4 Qz16a7 Qz16a5 Qz16a8 Qzcac Qz16ab Qz1698 Qz1699 Qz169a Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qzc1 Qzed Qzecf Qz1693 Qz381 Qzff Qz9a Qz383 Qz100 Qz159 Qzf2 Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137 Qz3de Qz3ab Qz3b2 Qzb2 Qzc Qz3df Qz3e0 Qz3e1 Qz76 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4 Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456 Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz317 Qz25e Qz46b Qz46f Qz464 Qz7cc Qz7aa Qz773 Qz747 Qz470 Qzf06 Qz491 Qz100c Qze07 Qz100f Qz1010 Qz169c Qz1021 Qz169e Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz353 Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qz3c4 Qz3d0 Qz4b7 Qz4b8 Qz9cf Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz311 Qzd9c Qzde4 Qz16ac Qz16b2 Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16b1 Qz16b0 Qze Qz16ae Qz20e Qz12 Qz3d7 Qz16b4 Qz13bb Qz125b Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc6 Qz1e0 Qz1df Qz3da Qz90 Qz8f Qzcc2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7 Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79 Qz130d Qza35 Qza36 Qz7a6 Qz16b5 Qz83b Qz5ca Qz823 Qz820 Qz845 Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34 Qzcbc Qzcff Qzcfe Qz16b7 Qz16c3 Qz16c2 Qz16c1 Qz30b Qz30d Qz30e Qz16bf Qz3b1 Qz123 Qz16c0 Qz16c4 Qz16db Qz16da Qz16af Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect Qz16dc Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qz1697 Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fc Qz1011 Qz1be Qza0d Qz1bb Qz1b9 Qz7a8 Qzdeb Qzfe Qz1b8 Qz169d Qz428 Qz429 Qz170b Qz1706 Qz1705 Qz171b Qz1716 Qz170c Qz1709 Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf95 Qzf26 Qz1701 Qzf2b Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz1700 Qze02 Qz1728 Qz160a Qz1609 Qz163d Qz1633 Qz1631 Qz1638 Qz1636 Qz162b Qz1707 Qze32 Qz172b Qz15ea Qzdf4 Qz1612 Qz1613 Qz161c Qz15cf Qz161b Qz15da Qz15f2 Qz172e Qzf8d Qzf8f Qz123c Qzf8b Qz1730 Qz162f Qz1732 Qz1734 Qz172f Qz1615 Qz162e Qze35 Qz1738 Qz1736 Qz1739 Qz173a Qz1733 Qz1634 Qz162c Qz1629 Qz163a Qz173e Qz173f Qz1731 Qz1735 Qz817 Qz1741 Qz1742 Qz1744 Qz142d Qzdec Qz1737 Qze03 Qze2a Qze00 Qz1745 Qz1740 Qz173c Qz173b Qz15fd Qz84a Qz1747 Qz172c Qz172d Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1729 Qz281 Qz174a Qz17ce Qz17cd Qz174c Qz17d1 Qz489 Qz12dc Qz785 Qze14 Qze15 Qzdfe Qzee9 Qzeee Qzeef Qz4d0 Qz1025 Qzee8 Qz4d4 Qzeec Qz17d2 Qz2da Qz9f4 Qzd9e Qzda2 Qz19d Qz1c6 Qz258 Qzec Qz1205 Qz972 Qz19c Qzf9 Qz1ad Qz1208 Qz1ae Qz1e7 Qz1225 Qz1c4 Qz71e Qz171 Qz2c0 Qz1c9c Qz1c98 Qz1226 Qz1c9d Qz204b Qz192f SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz1037 Qzfd8 Qz1031 Qz1e4 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz1026 Qz1038 Qz8ee Qz1252 Qz1253 Qz1254 Qz958 Qz1255 Qz1257 Qz1264 Qz1258 Qz1259 Qz13ba Qz16c5 Qz16c6 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz3d4 Qzcc5 Qz16c7 Qz204a Qz16c8 Qz1eb9 Qz1973 Qz2d9 Qz12a Qz1029 Qz2034 Qzda6 Qz190 Qz2035 Qz122d Qz204e Qz204f Qz2050 Qz2051 Qz2039 Qz2052 Qz2053 Qz1c45 Qz1c6b Qz2054 Qz2055 Qz49b Qz49c Qz2056 Qz2058 Qz2d7 Qz1af3 Qz1afd Qz2059 Qz2047 Qz2049 Qz1ebd Qzf4d Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf57 Qz310 Qz33f Qzf59 Qzf5a Qzf5d Qzf11 Qze73 Qzf60 Qz7f7 Qz87a Qz46a Qz205a Qze0d Qz487 Qz1a84 Qz1ea1 Qz1ea2 Qz1ea4 Qz1ee6 Qz1e56 Qz205b Qz13d2 Qz205e Qz205f Qz2061 Qz2038 Qz13b6 Qzf61 Qz350 Qzf5b Qz13b7 Qzf63 Qz364 Qz777 Qz775 Qzf62 Qz305 Qz314 Qz315 Qz316 Qz336 Qz337 Qz338 Qz339 Qz313 Qz33b Qz1d6 Qz82 Qz128 Qz37e Qz37f Qz2d4 Qz380 Qz471 Qz2d0 Qz18f Qz256 Qz255 Qz1de Qz473 Qz476 Qz478 Qz472 Qzf4e Qz475 Qz202 Qzb1 Qz2e8 Qz479 Qz47f Qz275 Qz482 Qz499 Qz47b Qz22 Qz481 Qz280 Qz47e Qz49d Qz95 Qz49e Qz49f Qz4a1 Qz4a9 Qz975 Qz4a4 Qz2062 Qz1a86 Qz976 Qz20 Qz4a2 Qz477 Qz1708 Qz2063 Qz960 Qz16f2 Qz2066 Qz13c8 Qz2067 Qz2065 Qz204c Qz2068 Qz1c6c Qz1e87 Qz795 Qz13db Qz344d Qz3450 Qz3451 Qz13e2 Qz4c6 Qz35c Qz363 Qz2759 Qz18e Qz1c6d Qz275a Qz1a82 Qz136 Qz13e1 Qz13e7 Qz275b Qz344c Qz3452 Qz2c98 Qz2d02 Qz2014 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz37d Qz13c3 Qz37c Qz13c4 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz1ba0 Qz3ba Qz197c Qz36b Qz78f Qz200a Qz1b4a Qz375 Qz1c62 Qz11bf Qzda3 Qzee1 Qz95c Qz1930 Qz312 Qz1b3c Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz787 Qz209e Qz2098 Qz2f9c Qz3049 Qz2f91 Qz2f99 Qz2fb3 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e Qz301f Qz20e8 Qz2744 Qz20f6 Qz20f5 Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1 Qz20bf Qzfa Qz1c19 Qz7cd Qz2083 Qz20d0 Qz120c Qzf33 Qz13e3 Qz1b2b Qz362 Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74 Qz1c2c Qz1c8c Qz1ce7 Qzf30 Qz2084 Qz1cb2 Qz1ce8 Qz20e4 Qz121b Qz11e9 Qz199c Qz207e Qz203 Qz1925 Qz774 Qz274d Qz1719 Qz2e78 Qz846 Qz31a4 Qz20eb Qz20b3 Qz304a Qz2018 Qz1feb Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a Qz2088 Qzfc2 Qz111c Qz13e8 Qz31a7 Qz31a8 Qz3453 Qz2f9a Qz1b7f Qzc93 Qz2007 Qz1fe0 Qz11c Qz2ed0 Qz2eb3 Qz19a5 Qz2e2e Qz19a3 Qz12f2 Qz2eee Qz87e Qz1308 Qz11d Qz1104 Qz783 Qz139 Qz2c8e Qz3024 Qz1fe7 Qz2e9a Qz2015 Qz0 Qz2fac Qz2fb4 Qz3476 Qz2f3c Qzbfd Qz3477 Qz1e47 Qz2dc7 Qz1e5c Qz2e6e Qz2e67 Qz348b Qz347d Qz3478 Qz2fc5 Qz376b Qz3454 Qz31a5 Qz780 Qz344b Qz376d Qz376e Qz376f Qz3770 Qz3771 Qz3772 Qz3773 Qz3774 Qz31a6 Qz376c Qz3775 Qz3776 Qz3777 Qz3784 Qz32e2 Qzfc5 Qz2ec3 Qz301e Qz1f62 Qz20af Qz20b0 Qzf1f Qz47c Qz190f Qz474 Qz200 Qz206 Qz207 Qz1923 Qz70 Qz2df Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz3060 Qz31f3 Qz3043 Qz3217 Qz2eae Qz30e1 Qz31ec Qz3218 Qz3052 Qz782 Qz18b3 Qz32bb Qz3020 Qz3292 Qz32da Qz31a2 Qz32e3 Qz208a Qz3067 Qz309f Qz1c5b Qz2ec2 Qz305f Qz1ae5 Qz30a1 Qz2ec7 Qz2ea5 Qz2dc Qz357 Qz1f71 Qz1b21 Qzeb Qz2ec5 Qz1b1f Qz13b8 Qz352 Qz1c01 Qz6f Qz274 Qz3789 Qz3788 Qz3785 Qz3215 Qz378a Qz33de Qz2ea6 Qz3216 Qz3213 Qz33e4 Qz33df Qz3212 Qz3206 Qz3040 Qz2ea1 Qz47d Qz331c Qz36a Qz31f0 Qz31f1 Qz3062 Qz1ba7 Qz2064 Qz33d Qzf5c Qzf4f Qz334e Qz3302 Qz32fb Qz3300 Qz30e2 Qz3310 BBCopy Qz2faa Qz3348 Qz334f Qz32ff Qz32e1 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qz338b Qz338c Qz13d6 Qz2ea4 Qz338d Qz365f Qz378b Qz378c Qz3541 Qz353f Qz353b Qz353c Qz19a8 Qz131a Qz2706 Qz3549 Qz31a3 Qz3050 Qz2db5 Qz18bb Qzd44 Qz2d86 Qz2115 Qzff3 Qz3449 Qz3117 Qz2e73.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.

Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz222e Qz2c78 Qz2a33 Qz2d87 Qz2208 Qz3455 Qz19bc Qz1864 Qz2d8a Qz19bf Qz2df0 Qz6c5 Qz2df1 Qz19ba Qzc94 Qz10f8 Qz1862 Qz2df4 Qz2df8 Qz19c0 Qz348c Qz2a32 Qz2de9 Qz19c3 Qz2dea Qz2df9 Qz348d Qz1755 Qz2005 Qz348a Qz3492 Qz3491 Qz3767 Qz1e33 Qz3768 Qz2c85 Qz3497 Qz378f Qz330e Qz3790 Qz3792 Qz3793 Qz1766 Qz3794 Qz3795 Qz3796 Qzf7a Qz9f1 Qz14a5 Qz1528 Qz151f Qz7f8 Qz1515 Qz144c Qz1537 Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qz144e Qz1f9a Qz7b2 Qz144a Qzd7a Qz84b Qzd8b Qz9a7 Qz14b5 Qz80b Qzd97 Qz9a8 Qz1501 Qze0f Qz9a9 Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz14b6 Qz1511 Qz1512 Qz13fb Qz146e Qz1516 Qzb1b Qza1 Qz1521 Qz1481 Qz1483 Qz1534 Qz15d5 Qz1454 Qz15df Qza2a Qzb48 Qzb49 Qzb33 Qz1d1 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz348 Qz34b Qz5d4 Qz5d6 ProtectedGlobal Qz9b1 Qz34e Qz7ad Qz9c8 Qzc4 Qz50f Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz30f Qz306 Qz462 Qz9e1 Qz849 Qz7f3 Qz988 Qz9d8 Qz81f Qz9d9 Qzb0 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd60 Qzd72 Qzc44 Qzd73 Qzcef Qzd74 Qzd69 Qz5bd Qz80c Qza11 Qzdfb Qz465 Qz309 Qz1ee Qzd2d Qza07 Qzd5 Qze0e Qz1445 Qz36e7 Qz36e8 Qz36e9 Qz36ea Qz15dd Qz270d Qz2b80 Qz1446 Qz1567 Qz10c4 Qz29f6 Qz8a Qza2 Qz8e Qz2e9 Qz9c Qz19b Qz3cf Qzc0 Qz9d Qz7d8 Qz7d6 Qz7da Qz7d9 Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f Qz1c0 Qz1b6 Qz7f0 Qz7f2 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz382 Qz5c9 Qz7f6 Qz525 Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz81e Qz83a Qz838 Qz82c Qz834 Qz143e Qz83c Qz143d Qz13f3 Qz19fa Qz1607 Qz197 Qz84f Qz11 Qz342 Qz2c1 Qzd02 Qza27 Qz17ec Qzd6e Qz14bb Qzdf9 Qz1f86 Qz5cd Qz1f8a Qz1492 Qz1493 Qz14a4 Qz1f94 Qz151a Qz157a Qz1f98 Qz10d5 Qz1750 Qz15ad Qz1710 Qz1f99 Qz1519 Qz1517 Qz1f92 Qz1455 Qz1f9c Qz1f93 Qzaff Qz1f9d Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz30c Qza14 Qza16 Qzd39 Qz1505 Qzd17 Qz822 Qz9c9 Qz459 Qzcfa Qzcf9 Qz1865 Qz3c6 Qz1306 Qz150d Qzd35 Qz9ab Qz9ca Qzd14 Qzc7 Qzd89 Qzd75 Qzd7f Qz1bd Qzdee Qzd6c Qzd71 Qz1f5c Qz1f58 Qz1866 Qzd16 Qz847 Qz8a6 Qz222d Qz9af Qz20f7 Qzd79 Qzd78 Qz8a5 Qz30ef Qz1857 Qz432 Qz30a Qz19be Qz1fdd Qz36ee Qzeba Qz9b0 Qz36ef Qz1564 Qz1583 Qz1f9b Qz36f8 Qz3700 Qze6a Qze6d Qz957 Qz3791 Qz1532 Qz1714 Qzd8a Qz36eb Qz36ec Qz36f7 Qz3701 Qz36e6 Qz3702 Qz3797 Qz3799 Qz379c Qz1fa9 Qz379d Qz30f1 Qz348e Qz14fe Qz1448 Qz1457 Qz150b Qz1459 Qz379e Qz3496 Qz2bb1 Qz18d0 Qz2c4 Qzd9f Qz17fa Qz379f Qz183e Qz184e Qz2ac3 Qz37a0 Qz37ba Qz37bb Qz37c1 Qz37c8 Qz37b9 Qz3943 Qz38cb Qz2ddd Qz32e0 Qz354d Qz2ad9 Qz3936 Qz1a5c.
Import panProps.
Import Qz370d Qz1514 Qz3713 Qz14f9 Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46 Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703 Qz370e Qz370f Qz1935 Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662 Qz33be Qz33bf Qz1a3e Qz1a4b Qz769 Qz2ada Qz33c0 Qz33c1 Qz145a Qz3710 Qz1a6f Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767 Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba Qz2713 Qz26a9 Qz2ab5 Qz33bb Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81 Qz370c Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721 Qz2ba9 Qz3570 Qz2bac Qz2baa Qz2b82 Qz14d4 Qz3542 Qz3544 Qz3392 Qz356d Qz3569 Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz3753 Qz374e Qz3750 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz2b81 Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz2bc2 Qz2ba6 Qz357d Qz2bae Qz21cc Qz209 Qz63c Qz1839 Qz3705 Qz2b8d Qz26c5 Qz33a4 Qz2b98 Qzc42 Qz2ab8 Qz317a Qz3169 Qz96 Qz33a5 Qz3161 Qz315e Qz3160 Qz2a34 Qz315f Qza0c Qz3306 Qz18ca Qzf20 Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz166b Qz848 Qz84d Qz33c6 Qz3174 Qz30f0 Qz33c7 Qz317b Qz2b8e Qz33c2 Qz3711 Qz3704 Qz3712 Qz1513 Qz248 Qz3757.

Import Qz143c Qz3758 Qz3759 Qz375d Qz3743 Qz2ac1 Qz15d3 Qz116e Qz19c8 Qz3744 Qz3747 Qz45f Qz9e8 Qz3b8a Qz3b8b Qz3b8e Qz3b79 Qz3d79 Qz3d7a Qz3b8d Qz270b Qz114b Qz394b Qz394a Qz37db Qz37d9 Qz37b8 Qz1f70 Qzcfb Qz114a Qz3945.
Import Qz3d7b.OpusSystemCutRun.
Import Qz3d7b.OpusSystemCutLate.
Import Qz3d7b.OpusSystemCutExtTarget.
Import Qz3d7b.OpusSystemCutEntry.
Import Qz3541 Qz353f Qz353c Qz353b Qz338d Qz2bac Qz2baa Qz3543 Qz2b8d Qz1566 Qz3544 Qz33a4 Qz3545 Qz3350 Qz3391 Qz19cd Qz26c5 Qz118b Qz1775 Qz848 Qz3546 Qz316f Qz70 Qz3547 Qzf20 Qz2ea5 Qz81c Qzf58 Qz166b Qz3309 Qz3548 Qz33d8 Qz33d7 Qz33c9 Qz33ca Qz2ef Qz316a Qz3169 Qz3353 Qz12c Qz2bbe Qz1480 Qz2bae Qz2ba7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qz145a Qz1ef8 Qz3549 Qz354a Qz2706 Qzd80 Qz1cd5 Qz26ad Qz13fc Qz13fa Qzd77 Qzf1f Qzd Qzb Qz190f Qz150d Qzcfb Qz45f Qzd7d Qz45e Qz96 Qz207 Qzd9f Qz26 Qz30c Qzcfa Qz19d2 Qz184e Qzd02 Qz1e Qz95b Qz2c4 Qze13 Qz9f8 Qz2df Qz18e9 Qz7ca Qz1928 Qzda3 Qz1dd Qz1d0 Qza0 Qz10f8 Qz30f0 Qz354b Qz354c Qz33dd Qz33c7 Qz354d Qz3175 Qz3302 Qz3174 Qz32e0 Qz3050 Qz3052 Qz2db5 Qz18bb Qzd8c Qz1e33 Qz312 Qz34c Qz782 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qza01 Qz114b Qz1583 Qz1f70 Qz15af Qz7b1 Qz2ddd Qz7b0 Qz114a Qz18b3 Qz1567 Qz3757 Qz3759 Qz37b9 Qz270b Qz9b Qz3392 Qz3576 Qz3569 Qz3570 Qz3575 Qz3357 Qz2bb2 Qz2e75 Qz3354 Qz1a70 Qz357e Qz3584 Qz3585 Qz2bab Qz13d6 Qz3589 Qz357f Qz3582 Qz357c Qz317b Qz1a40 Qz3566 Qz2b8e Qz2bc2 Qz3307 Qz1a0 Qz3590 Qz358f Qz3556 Qz19a8 Qz21cc Qz116e Qz2bc3 Qz3704 Qz3705 Qz370a Qz3755 Qz3756 Qz38c3 Qz37a2 Qz37a3 Qz37a4 Qz38c4 Qz38c8 Qz1459 Qz30e3 Qz1839 Qz317a Qz1a4a Qz38c9 Qz351 Qz509 Qz2be Qzcf0 Qz50f Qz19a7 Qzd44 Qz19b9 Qz18c0 Qz358d Qz38ca Qz38cb Qz3944 Qz3943 Qz3760 Qz37a0 Qz2ac3 Qz3d7a Qz3945.
Import Qz3d7b.OpusSystemCutRun.
Import Qz3d7b.OpusSystemCutLate.
Import Qz3d7b.OpusSystemCutBind.
Import Qz3d7f.OpusSystemCutAreaPublication.
Import Qz3d80.OpusSystemCutLaterReady.
Import Qz3d81.OpusSystemCutHistoryDriverTables.
Import Qz3d81.OpusSystemCutHistoryLaunchHeap.
Import Qz351.
Import panLang.
Import Qz2a36 Qz1684 Qz1a4a Qzcef Qz1953 Qz1a47 Qz166d Qz1a40 Qz26c9 Qz265b.
Import Qz3d81.OpusSystemCutFirstScan.
Import Qz3d81.OpusSystemCutFirstSeed.
Import Qz3d81.OpusSystemCutFirstMark.
Import Qz3d7b.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz3d7a Qz3ff1 Qz3ff2 Qz3ff3 Qz4093.
(** * The facts of the scan at every merge of a system call, with the archive or with the empty block *)
Lemma later_merge_archive input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->later_transaction_returns start(lower+1+1) ->lower+1+1<=clock inc ->later_call_merge start inc ->
exists sys out packet bs pl rows n bo arr,reached Qz15.entry_call start output_init out /\reached output_init out body sys /\
reached body sys system_incorporate_then_mark inc /\Qz3d7a.system_scan_facts start sys out inc inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b & first & sys & Rb & First & After & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_clock_bound _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2 & P2).
assert(Late:later_run body sys (ValWord(n2w 0)) inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,has_word sys(strlit "target")target)by exact(returning_system_target_local_later sys inc _(proj1 Ms)Late).
destruct(later_call_requests input ctxt s0 k(lower+1)D U2 P2(system_returns_hold input ctxt s0 k(lower+1)D U P Seeds)Txs
sys b first Rs ltac:(lia)Rb First After Target)as(bo & arr & pl & rows & n & bs & cell & Places & State).
destruct Places as(b1 & Rb1 & Pl & _ & _ & _ & Low & _ & KeyLo & _).
pose proof(unique_beacon_call_state start b b1(proj1 M)Rb Rb1)as <-.
pose proof State as((Cat & Cache & Link & Seed & Order) & Arch & Addr).
assert(Hist:reached beacon_call_site b body sys).
{ destruct Target as(target & Target);destruct(system_beacon_operand input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2 & B2 & Path & _).
pose proof(unique_beacon_call_state start b b2(proj1 M)Rb B2)as <-;exact Path. }
destruct(history_entry_live start sys bs arr M(declaration_base _ _ _ D)Rs Cache)as(v & prev & hp & H & Al & _).
pose proof(Arch hp H Al)as Archive.
assert(Miss:system_launch_operand sys)
by exact(kept_addresses_launch input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Qz3d81.OpusSystemCutFacts.scan_facts_at_merge input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)
as(o & inc2 & packet & Root & To & Seen2 & Name2 & Scan).
pose proof(incorporate_site_unique sys inc inc2(proj1 Ms)Seen Seen2)as <-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma beacon_merge_empty input ctxt s0 k lower inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->lower+1+1<=clock inc ->beacon_call_merge start inc ->
exists sys out packet bs pl rows n bo arr,reached Qz15.entry_call start output_init out /\reached output_init out body sys /\
reached body sys system_incorporate_then_mark inc /\open_scan_facts start sys out inc packet bs pl rows n bo arr /\Qz2a35.block_outer_empty inc bs.
Proof.
intros D start U P Seeds Time(b & sys & Rb & Entry & Hist & Rs & Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(path_clock_bound _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:state_frame sys=state_frame b)by(destruct Entry as(vs & bd & ls & rt & _ & _ & ->);reflexivity).
assert(Late:later_run body sys (ValWord(n2w 0)) inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(timed_beacon_witness_catalog input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)
as(bo & arr & pl & rows & n & bs & cell & _ & PlB & _ & CellFit & CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qz150d.prior_withdrawal_catalog_frame b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:entry_cache start sys bs arr).
{ change(entry_cache start(state_frame sys)bs arr);rewrite Fr.
exact(beacon_entry_cache input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(block_key_address bs)).
{ destruct(initialized_first_system_tables input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2 & f2 & bo2 & B2 & R2 & _ & (bs2 & _ & _ & _ & _ & _ & Bs2 & _ & _ & Lo & _) & _).
pose proof(unique_beacon_call_state start b b2(proj1 M)Rb B2)as <-.
pose proof(reached_keeps_key _ _(proj1 Qz9fa.block_pointer_after_init)beacon_call_site b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_ & Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as <-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(unique_beacon_call_state start b b2(proj1 M)Rb B2)as <-.
unfold has_word in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(beacon_entry_packet input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_ & Seed & Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:system_launch_operand sys).
{ apply(initialized_system_launch_operand input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(unique_beacon_call_state start b b1(proj1 M)Rb B1)as <-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,live_cache sys w q ->forall c l,instance_segments q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b0 & hp & ws & bs0 & bo0 & item & At0 & _ & H & Hi & Bs0 & Early & Work & CacheB & _).
pose proof(unique_beacon_call_state start b b0(proj1 M)Rb At0)as <-.
rewrite Bs in Bs0;injection Bs0 as <-.
intros w q Live c l Seg;change(live_cache(state_frame sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h & P1 & _ & _ & _ & W & (_ & Ptr) & _ & _ & R).
change(instance_ready b h q)in R.
destruct CacheB as(W0 & (_ & Ptr0) & _ & _ & R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as <-.
assert(Eq:q=item).
{ refine(reusable_address_unique b h hp q item(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0) _).
change(gas_cell b ws 32=Word(table_address q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:initial_block_tables sys bs).
{ destruct(first_beacon_table_groups input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & hdr & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & B1 & _ & F1 & _ & _ & (_ & Bs1 & _) & _ & _ & Init & _).
pose proof(unique_beacon_call_state start b b1(proj1 M)Rb B1)as <-.
rewrite Bs in Bs1;injection Bs1 as <-.
change(initial_block_tables(state_frame sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(initialized_first_slab_layout input ctxt s0 k sys(lower+1)D Rs Tsys U P)
as(b1 & f1 & bs1 & pl1 & rows1 & n1 & bo1 & arr1 & lo & buf & hp & B1 & _ & F1 & _ & _ & _ & _ & _ & _ & Slab & Buf & _ & LoLow & _).
pose proof(unique_beacon_call_state start b b1(proj1 M)Rb B1)as <-.
assert(SlabSys:forall key,FLOOKUP(globals sys)builder_key=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(state_frame sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as <-.
change(initialized_builder_tables(state_frame sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(open_facts_first input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia) Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(o & inc2 & packet & Ro & To & Seen2 & _ & Scan).
pose proof(incorporate_site_unique sys inc inc2(proj1 Ms)Seen Seen2)as <-.
destruct(first_outer_empty input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia) Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(inc3 & Seen3 & Outer).
pose proof(incorporate_site_unique sys inc inc3(proj1 Ms)Seen Seen3)as <-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen(conj Scan Outer)))).
Qed.
End Qz4094.

Module Qz4095.
Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import Qz370d.







Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.







Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qz2ab8.
Import Qz3169 Qz96.

Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz3570 Qz2bac Qz2baa Qz2bae Qz2b82 Qz14d4 Qz2ba8 Qz33a5 Qz3542 Qz3544 Qz3392 Qz317a Qz317b Qz33c7 Qz356d Qz3569 Qz166b Qz19c8 Qza12 Qzc42.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz21cc Qz3753 Qz374e Qz3750 Qz3712 Qz3705 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz3177 Qz2b81.
Import Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz18cb Qz3704 Qz2b8e Qz2bc2 Qz2ba6 Qz357d.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz2bae Qz21cc Qz209 Qz63c Qz317b Qz317a Qz1839 Qz3705.

Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import Qz370d.







Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.







Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qz2ab8.
Import Qz3169 Qz96.

Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz3570 Qz2bac Qz2baa Qz2bae Qz2b82 Qz14d4 Qz2ba8 Qz33a5 Qz3542 Qz3544 Qz3392 Qz317a Qz317b Qz33c7 Qz356d Qz3569 Qz166b Qz19c8 Qza12 Qzc42.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz21cc Qz3753 Qz374e Qz3750 Qz3712 Qz3705 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz3177 Qz2b81.
Import Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz18cb Qz3704 Qz2b8e Qz2bc2 Qz2ba6 Qz357d.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz2bae Qz21cc Qz209 Qz63c Qz317b Qz317a Qz1839 Qz3705.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz317b Qz2b8e Qz33c2 Qz3711.
Import Qz3704 Qz3712 Qz1513 Qz248 Qz3757 Qz3758.

Import Qz143c.
Import Qz3758 Qz3759 Qz375d Qz3743 Qz2ac1 Qz15d3 Qz116e Qz19c8.
Import Qz3744 Qz3747 Qz45f Qz9e8 Qz3b79 Qz3b8e Qz3b8a Qz3b8b Qz3b8d.
Import Qz375c Qz4048 Qz4049.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(** * The seed of the merge inside a system call *)
Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v
z0 h0 previous prior oldOwn oldTx:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys system_incorporate_then_mark en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call en (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->entry_cache start sys bs arr ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
let Q:=target_segments z0 h0 bs prior in
top_state z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn (n2w 88:word 64)(w2n bs+80-88) ->
(forall b k,upper_cache bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->
prior_block_inners z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->
account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->owns_kept Q z0 en ->
(forall c l,Q c l ->w2n buf+64<=w2n c /\history_reads_within en dir (away_from c l) /\
forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall p k,instance_segments ix p k ->segment_apart c l p k) ->
(forall b final,reached system_incorporate_call en builder_incorporation_call b ->
state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->
rows_at_base b bs arr /\transaction_fields_after_record b tx /\
history_builder_set sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->
(forall b q c len,state_frame b=state_frame en ->target_clear sys bs tx arr q ->instance_segments q c len ->
runtime_tables_owning b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len))) ->
exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor
Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q
Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys system_incorporate_call en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:witness_cache_after_workspaces start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ Code ltac:(vm_compute;reflexivity) Seen)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
(* The account index ends below the transaction record. The message and
    both warm tables start above that record, even after index growth. *)
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k R Piece);lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\instance_segments q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q & Iq & _ & Rq & _ & Seg).
exists q;split;[|exact Seg].
exact(saved_target_clear z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->history_reads_within b dir (away_from c l)).
{ intros c l J;exact(area_reads_same en b dir (away_from c l) Frame (proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat ReadsB). }
destruct(ordinary_set_builder_finished input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G) ltac:(now rewrite G) L F I Before Hi Align Stable U P ltac:(lia) Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia) Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words QClear ReadsAll
(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece)
(fun c l J=>match QClear c l J with conj _ (ex_intro _ q (conj Cl Seg))=>
prior_scan_seed_apart b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs (Owned0 b q c l Frame Cl Seg)(ReadsB c l J) end))as(Finished0 & _).
pose proof(narrow_finished_scan b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(account_snapshot_frame z0 en b bs tx Frame(account_snapshot_trans z0 sys en bs tx ZSys SysEn)). }
assert(Ks:owns_kept Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(registry_seeded start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws (N.max(w2n nib+64)(w2n sponge_frontier))
h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia) ArrFloor Small ltac:(lia) BOend ltac:(lia) ltac:(lia) ArrBuf ltac:(lia) Hi Packet ltac:(lia)
ltac:(change(w2n sponge_frontier)with 2701132496 in *;lia) Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners
(eq_trans(reached_domain _ _ _ _ SysS)Dom0)(eq_trans(Qz63c.reached_byte_order _ _ _ _ SysS)Byte0)
Fs Ks (fun c l J=>proj1(QSeg c l J))).
Qed.
End Qz4095.

Module Qz4096.
Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import Qz370d.







Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.







Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qz2ab8.
Import Qz3169 Qz96.

Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz3570 Qz2bac Qz2baa Qz2bae Qz2b82 Qz14d4 Qz2ba8 Qz33a5 Qz3542 Qz3544 Qz3392 Qz317a Qz317b Qz33c7 Qz356d Qz3569 Qz166b Qz19c8 Qza12 Qzc42.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz21cc Qz3753 Qz374e Qz3750 Qz3712 Qz3705 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz3177 Qz2b81.
Import Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz18cb Qz3704 Qz2b8e Qz2bc2 Qz2ba6 Qz357d.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz2bae Qz21cc Qz209 Qz63c Qz317b Qz317a Qz1839 Qz3705.

Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import Qz370d.







Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.







Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qz2ab8.
Import Qz3169 Qz96.

Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz3570 Qz2bac Qz2baa Qz2bae Qz2b82 Qz14d4 Qz2ba8 Qz33a5 Qz3542 Qz3544 Qz3392 Qz317a Qz317b Qz33c7 Qz356d Qz3569 Qz166b Qz19c8 Qza12 Qzc42.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz21cc Qz3753 Qz374e Qz3750 Qz3712 Qz3705 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz3177 Qz2b81.
Import Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz18cb Qz3704 Qz2b8e Qz2bc2 Qz2ba6 Qz357d.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz2bae Qz21cc Qz209 Qz63c Qz317b Qz317a Qz1839 Qz3705.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz317b Qz2b8e Qz33c2 Qz3711.
Import Qz3704 Qz3712 Qz1513 Qz248 Qz3757 Qz3758.

Import Qz143c.
Import Qz3758 Qz3759 Qz375d Qz3743 Qz2ac1 Qz15d3 Qz116e Qz19c8.
Import Qz3744 Qz3747 Qz45f Qz9e8 Qz3b79 Qz3b8e Qz3b8a Qz3b8b Qz3b8d.
Import Qz3d7a Qz375c Qz4048 Qz4049.
Import Qz4095.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(** * The seed at a later system call, from the facts of its scan *)
Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init o ->reached output_init o body sys ->
reached body sys system_incorporate_then_mark inc ->system_scan_facts start sys o inc inc packet bs pl rows n bo arr ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call inc (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->
exists tx extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & z0 & h0 & previous & prior & oldOwn & oldTx & Facts).
cbv zeta in Facts.
destruct Facts as(F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38 & F39 & F40 & F41 & F42 & F43 & F44 & F45 & F46 & F47 & F48 & F49 & F50 & F51 & F52 & F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx
D (declaration_base _ _ _ D) Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End Qz4096.

Module Qz4097.
Import Qz3744.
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
Import asm.
Import Parameters.
Import Qzd80 Qz265b Qz84d Qzd77 Qz2689 Qz1ef8 Qzd7d Qz1734 Qz268c Qzc45 Qz2bbe Qz1a3e Qz1773 Qz19cd Qzf20 Qz2a34 Qza01 Qz1a28 Qz1a57 Qz19c5 Qz1a0.
Import Qz2ba8 Qz3171 Qz3176 Qz3177 Qz2ab8 Qz848 Qz819 Qz12c Qza12 Qz1aa4 Qz19c8 Qzd81 Qz2135 Qz2ab6 Qz15fd Qz145a Qzf0f Qz166b Qz3175 Qz2606 Qz2ba4 Qz1e Qz15 Qz1d0 Qz26d5 Qz118b Qza0 Qza0c Qzf Qzd.
Import Qz3178 Qz1a69.
Import HostMemory.
Import Qz3179 Qz1a56 Qz26d2 Qz2a6f Qz17b6 Qz3396 Qz3395 Qz26ad Qz2a8f Qz3394.
Import Qz36d5 Qz33c5 Qz33c7 Qz1db Qz3175 Qzfff Qz15 Qz1e3 Qzc46 Qz130e Qz7b0.
Import Qz3745 Qz3722 Qz3705 Qz370a Qz2bae Qz30e3 Qz21cc Qz1cd5 Qz63c Qz2bbe Qza0 Qz1480.
Import Qz3718 Qz371a Qz371d Qz176e Qz265b.
Import Qz3747 Qz375e Qz3750 Qz2ac1 Qz15d3 Qz116e Qz19c8 Qz1513 Qza01 Qz7b1 Qz19c5.
Import Qz15af.
Import Qz3760 Qz3759 Qz3758 Qz2bb2 Qz143c Qz13fa Qz9c3 Qz257 Qz13fc Qz1dd Qz2ef Qz9b.
Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import Qz370d.







Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.







Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qz2ab8.
Import Qz3169 Qz96.

Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz3570 Qz2bac Qz2baa Qz2bae Qz2b82 Qz14d4 Qz2ba8 Qz33a5 Qz3542 Qz3544 Qz3392 Qz317a Qz317b Qz33c7 Qz356d Qz3569 Qz166b Qz19c8 Qza12 Qzc42.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz21cc Qz3753 Qz374e Qz3750 Qz3712 Qz3705 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz3177 Qz2b81.
Import Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz18cb Qz3704 Qz2b8e Qz2bc2 Qz2ba6 Qz357d.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz2bae Qz21cc Qz209 Qz63c Qz317b Qz317a Qz1839 Qz3705.

Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz317b Qz2b8e Qz33c2 Qz3711.
Import Qz3704 Qz3712 Qz1513 Qz248 Qz3757 Qz3758.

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
Import asm.
Import Parameters.
Import Qzd80 Qz265b Qz84d Qzd77 Qz2689 Qz12c Qzd Qz1ef8 Qzd7d Qz1734 Qz15fd Qz268c Qz2ab8 Qz19c8 Qzc45 Qzf0f Qz2bbe Qz1a3e Qz1773 Qz19cd Qzd81 Qzf20 Qzf Qz2a34 Qza12 Qza01 Qz1a28 Qz1a57 Qz2135 Qz1aa4 Qz19c5 Qz1a0 Qz118b Qz145a.
Import Qz374e Qz3750.
Import Qz2bbf Qz374f Qz3751 Qz3752.
Import Qz2ba4 Qz2aa8 Qz2a35 Qz19f Qz315f Qz3748.
Open Scope N_scope.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz143c.
Import Qz3759 Qz3758 Qz375f Qz2bb2.
Import Qz370e Qz3710 Qz317b Qz2b8d Qz166b Qz26c5.
Import Qz33a4.
Import Qz3169.
Import Qz315e.
Import Qz315f.
Import Qz2606.
Import Qz12c Qz96 Qz819.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.









Import Qz370d.







Import Qz1514.











Import Qz3711 Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.






Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.







Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.

Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qz2ab8.
Import Qz3169 Qz96.

Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz3570 Qz2bac Qz2baa Qz2bae Qz2b82 Qz14d4 Qz2ba8 Qz33a5 Qz3542 Qz3544 Qz3392 Qz317a Qz317b Qz33c7 Qz356d Qz3569 Qz166b Qz19c8 Qza12 Qzc42.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz21cc Qz3753 Qz374e Qz3750 Qz3712 Qz3705 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz3177 Qz2b81.
Import Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz18cb Qz3704 Qz2b8e Qz2bc2 Qz2ba6 Qz357d.

Import Qz36e4.
Import Qz3754 Qz2bb2 Qz3305 Qz2ba5 Qz2bb1.
Import Qz375c Qz2ab9 Qz370a.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * The seed of the merge at the first system call, where the block has no storage table *)
Theorem first_scan_seeded (initial b final s:S) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 old:
mapped initial ->reached Qz15.entry_call initial builder_incorporation_call b ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->
transaction_fields_after_record b tx ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
finished_scan b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo (fun _ _=>False) ->
state_frame s=state_frame final ->
reached Qz15.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
List.Forall2(represents_block_row b bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready b h0 r) ->
Qz2a35.block_outer_empty b bs ->
exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf BufTx Fields MsgP PacketStop
(mid & last & rv & hp0 & outer & sources & Rm & Ws & Dir & Floor & Pair & Late & Tail & Exit & _ & KeptQ & Seen & WarmMid & Kept)
En At Rows Ready Empty.
pose proof(eq_trans En Exit)as Fs.
destruct(archive_region_reserved b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo _
Kept WarmMid MsgP PacketStop)
as(X & ws1 & item & hp & origin & registry & regions & parts & records & zones & st & ix & Loop & Work & R & Peers & Heads & WX &
Name1 & Data & Hp & Cat & Group & Accounts & Private & NameS & WidthS & CatS & NameI & ReadyI & RtE & AwayW & ByPacket & LowReads & WReads & Layout &
Protected & Based & TxWords & Stable & KeptW & Snap & HighBuf).
set(E:=archive_region last hp dir registry regions X packet st ix(history_cut arr)item parts zones)in *.
assert(SouE:forall r,List.In r sources ->table_bytes r=32 ->apart_from E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
pose proof Kept as(((X1 & _ & _ & _ & _ & (St & Marks) & _) & _) & _).
assert(Whole:account_snapshot b s bs tx).
{ refine(account_snapshot_frame b last s bs tx Fs(account_snapshot_trans b mid last bs tx Seen _)).
exact(conj(storage_scan_snapshot mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(source_forall2_left _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br & Ib & (_ & Field) & _).
destruct(proj1 Whole spec J b h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl))as(Final & KeepBr).
assert(EmptyS:Qz2a35.block_outer_empty s bs).
{ intros bw Cw;change(record_offset spec)with 32 in Final,Field;rewrite Final in Cw;injection Cw as <-.
pose proof(Empty _ Field)as Zero;unfold Qz19f.root_known_empty,gas_cell in *.
rewrite(KeepBr(table_address br)88(table_address br+n2w 56)%w);[exact Zero|left;split;reflexivity|].
pose proof(instance_span b h0 br _ _(Ready br Ib)(or_introl(conj eq_refl eq_refl)))as(_ & Top).
pose proof(w2n_lt h0);unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct(history_stable_frame mid last s bs tx sources Fs Stable)as(h1 & os & fs & Bl & Tr & Rd & Ap & _).
pose proof(indexed_storage_loop_frame last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Fs Loop)as Post.
pose proof(proj1(proj1 Post))as(hp2 & os2 & fs2 & warm & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:transaction_fields_after_record s tx).
{ apply(transaction_field_floor_frame b s tx Fields).
intros sp I;pose proof(tx_record_offsets sp I).
transitivity(gas_cell last tx(record_offset sp));[exact(f_equal(fun x=>gas_cell x tx(record_offset sp))Fs)|].
unfold gas_cell;apply TxWords;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
set(none:=fun(_:word 64)(_:N)=>False).
assert(ClearN:group_clear s bs tx none).
{ split;[intros h b0 k _ [] |intros h o f _ _ _ _ r _ b0 k c l []]. }
destruct(cleared_registered_group mid s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X none none
(proj1 Post)(account_workspace_frame last s bs tx buf arr msg owns X Fs Work)
(history_stable_frame mid last s bs tx sources Fs Stable)(builder_storage_peer_frame last s bs bo buf _ Fs Peers)
Order Front Small Before Fit OB OT K L ltac:(lia) (represented_rows_frame last s bs _ Fs Based) FieldsE
(storage_iterator_rows_frame last s hp0 sources X Fs R) Floor Pair ClearN (fun r _ _ c l p k J _=>match J with end)
(fun c l J=>match J with end))as(hpT & oldT & others & Top & Members).
{ intros h o O D r I b0 k c l []. }
assert(Same:(fun c l=>merge_protected bs tx none c l \/none c l)=merge_protected bs tx none).
{ apply functional_extensionality;intro c;apply functional_extensionality;intro l;apply propositional_extensionality;unfold none;tauto. }
rewrite Same in Top.
pose proof Top as(_ & _ & _ & _ & _ & RowsT & _ & ReadyT & _).
destruct(source_forall2_left _ _ _ RowsT spec(in_or_app _ _ _(or_introl J)))as(bt & It & (_ & FieldT) & _).
change(gas_cell s bs 32=panSem.Word(table_address bt))in FieldT.
pose proof(EmptyS _ FieldT)as ZeroT.
exists none,0,none.
refine(seeded_merge_core initial s hpT bs tx arr oldT others hp0 outer sources none 0 none M At Top
(storage_iterator_directory_snapshot mid s tx hp0 outer sources Dir (storage_outer_snapshot_frame mid last s tx Fs Snap) Ts)
Members _ (fun _ _=>N.le_0_l _) _ Floor FieldsE).
- intros bw Cw;rewrite FieldT in Cw;injection Cw as <-;split.
+ exact(proj1(empty_block_registry s hpT bt _ _(ReadyT bt It)ZeroT)).
+ intros r Ir Er;refine(proj2(empty_block_registry s hpT r(n2w 0)(fun _=>True)(ReadyT r Ir) _));rewrite Er;exact ZeroT.
- intros bw Cw;rewrite FieldT in Cw;injection Cw as <-.
exact(proj1(empty_block_registry s hpT bt _ _(ReadyT bt It)ZeroT)).
Qed.
End Qz4097.

Module Qz4098.
(* The first system call: its scan starts with an empty storage registry, so its
   packet keeps the words that the mark reads. Follows OpusPairsRequest.packet_at_mark. *)
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qz370d.


Import Qz1514.

Import Qz3713.
Import Qz14f9.
Import Qz2baf Qz1765 Qz2a98 Qz14ff Qz1770 Qz1773 Qzc46.

Import Qz19fb Qz2bc3 Qz1508 Qz14eb Qz1507 Qz1509 Qz3703.
Import Qz370e.



Import Qz370f.

Import Qz1935.
Import Qz2ba5 Qz14fc Qz1565 Qz14fd Qz1666 Qz19ec Qz19e7 Qz1662.
Import Qz33be Qz33bf Qz1a3e Qz1a4b Qz769.
Import Qz2ada.
Import Qz33c0 Qz33c1 Qz145a.
Import Qz3710.
Import Qz1a6f.
Import Qz2bb0 Qz32f8 Qz1566 Qz18c9 Qz1767.
Import Qz33b4 Qz33b6 Qz33bc Qz33b9 Qz33ba.
Import Qz2713 Qz26a9 Qz2ab5 Qz33bb.
Import Qz3162 Qz1a39 Qzd7b Qzf0f Qzd81.
Import Qz370c.
Import Qz3720 Qzdff Qz265b Qz3714 Qz3715 Qz3716 Qz3717 Qz3718 Qz3719 Qz371a Qz371b Qz371c Qz371d Qz371f Qz3721.
Import Qz2ba9.


Import Qz3570 Qz2bac Qz2baa Qz2b82 Qz14d4 Qz3542 Qz3544 Qz3392 Qz356d Qz3569.
Import Qz3748 Qz9b Qzc8c Qz2ef Qz9c3 Qz1aa5 Qz3753 Qz374e Qz3750 Qz3575 Qz3573 Qz3571 Qz356f Qz2b83 Qz3556 Qz2b81.
Import Qz3754 Qz3722 Qz89e Qz15d0 Qz2bc1 Qz3394 Qz2ba7 Qz2bc2 Qz2ba6 Qz357d.
Import Qz2bae Qz21cc Qz209 Qz63c Qz1839 Qz3705.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.

Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.

Import Qz3306 Qz18ca Qzf20.
Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Import Qz33c7 Qz317b Qz2b8e Qz33c2 Qz3711.
Import Qz3704 Qz3712 Qz1513 Qz248 Qz3757 Qz3758.

Import Qz143c.
Import Qz3758 Qz3759 Qz375d Qz3743 Qz2ac1 Qz15d3 Qz116e Qz19c8.
Import Qz3744 Qz3747 Qz9e8 Qz3b79 Qz3b8e Qz3b8a Qz3b8d.
Import Qz3b8b Qz375c Qz4097 Qz3ff1 Qz45f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
(** * The seed of the merge at the first system call *)
Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys system_incorporate_then_mark en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call en (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->entry_cache start sys bs arr ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
let Q:=fun (_:word 64)(_:N)=>False in
Qz2a35.block_outer_empty en bs ->
(forall b final,reached system_incorporate_call en builder_incorporation_call b ->
state_frame b=state_frame en ->evaluate(builder_incorporation_call,b)=(None,final) ->
rows_at_base b bs arr /\transaction_fields_after_record b tx /\
history_builder_set sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->
exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor
Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q
OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys system_incorporate_call en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:witness_cache_after_workspaces start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ Code ltac:(vm_compute;reflexivity) Seen)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
(* The account index ends below the transaction record. The message and
    both warm tables start above that record, even after index growth. *)
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k R Piece);lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat (fun c l (J:Q c l)=>match J with end)). }
destruct(ordinary_set_builder_finished input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G) ltac:(now rewrite G) L F I Before Hi Align Stable U P ltac:(lia) Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia) Published Iterator
OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words (fun c l (J:Q c l)=>match J with end) ReadsAll
(fun _ _ _ _ _ _ _ _ p0 k0 (J:Q p0 k0)=>match J with end)
(fun c l (J:Q c l)=>match J with end))as(Finished0 & _).
pose proof(narrow_finished_scan b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:Qz2a35.block_outer_empty b bs)by exact(Qz2a35.block_empty_frame en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(represents_block_row b bs)(block_rows++[account_index_table])old /\forall r,List.In r old ->instance_ready b h0 r).
{ pose proof Input as(_ & h0 & _ & _ & _ & old & fresh & _ & _ & _ & BlO & _ & _ & StrongO & _).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0 & old & RowsO & ReadyO).
exact(first_scan_seeded start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws (N.max(w2n nib+64)(w2n sponge_frontier)) h0 old
M0 Rb0 ltac:(lia) ArrFloor Small ltac:(lia) BOend ltac:(lia) ltac:(lia) ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init o ->reached output_init o body sys ->
reached body sys system_incorporate_then_mark inc ->open_scan_facts start sys o inc packet bs pl rows n bo arr ->Qz2a35.block_outer_empty inc bs ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call inc (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->
exists tx extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38 & F39 & F40 & F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v
D (declaration_base _ _ _ D) Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer (fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End Qz4098.

Module Qz4099.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qzca8 Qzeb Qz6f Qza1 Qzff3 Qzaf Qz7cd Qz5d5.
Import Qz19c1 Qzc8e Qz6c5 Qz70.
Import Qzc8f Qzc91 Qz351 Qz34e.
Import Qz1833 Qz1832 Qz2e3 Qz30f.
Import Qz459 Qz953 Qzcfb Qz208 Qzd37 Qz1752 Qz1753 Qzd6a Qza16 Qz248.
Import Qz3ce Qz150c Qz1754 Qz1488.
Import Qzd83 Qzd7f Qzd77 Qz1564 Qz822 Qzb0 Qz24f Qz1d5.
Import Qz1756 Qz4b6.
Import Qz7ad Qz339 Qz33b Qz9ec Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz96 Qz9f2 Qz9c9.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz86f Qzde2.
Import Qz1306 Qz20f7 Qzd Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz7ca Qz9ab Qz30ef Qz30f0 Qz9ca Qzd14 Qz1a0 Qzc7.
Import Qz30f1 Qz19c4.
Import Qz1865 Qz1bd Qza0c Qz819 Qz3c6 Qz1855 Qz2ab Qz250 Qz24e Qzdaa Qza14 Qz7b1 Qza0 Qz7b0 Qzfff.
Import Qz9b.
Import Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37db Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c.
Import Qz37e3.
Import Qz147f Qz1480 Qz1481 Qz1482 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz3fc7 Qz3fbb.
Import Qz3b8d Qz375c Qz4043 Qz4047 Qz4046 Qz404b Qz19c8 Qz1aa8 Qze2a Qze29 Qz1e76.

Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0 Qz3c6a Qz1dd.
Import Qz3d7b.OpusSystemCutLater.
Import Qz404c Qz4092 Qz3ff5 Qz4094 Qz4096 Qz4098.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls merge_program merge_heap_price.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
(** * The price of the merge inside every system call of every covered run *)
Theorem system_seeded_from input ctxt s0 k lower sys (s:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
payment_seeds start(lower+1) ->later_transaction_returns start(lower+1+1) ->
reached Qz15.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->
exists bs tx arr extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(system_merge_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & final & Seen & Build & Frame & Run & Site & Fe & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(path_clock_bound _ _ _ _ Build)as T3.
assert(Late:lower+1+1<=clock inc)by lia.
destruct(every_merge_is_beacon_or_later input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(beacon_merge_empty input ctxt s0 k lower inc D U P Seeds Late First)as(sys1 & out & packet & bs & pl & rows & n & bo & arr & Ro & To & Se & Facts & Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
- destruct(later_merge_archive input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1 & out & packet & bs & pl & rows & n & bo & arr & Ro & To & Se & Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact Seed.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached Qz15.entry_call(set_clock k s0) sys_body sys ->reached sys_body sys merge_program s ->
exists bs tx arr extra H Old,seeded_merge s bs tx arr extra H Old).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys s Root At.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts (N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0 (N.le_0_l _) U1 P1)as(Txs & _).
destruct(system_seeded_from input ctxt s0 (k+2) 0 (more_clock 2 sys) (more_clock 2 s) D U1 P1 Seeds Txs
(more_reached 2 _ _ _ _ Root) (more_reached 2 _ _ _ _ At) (N.le_add_l _ _))as(bs & tx & arr & extra & H & Old & Seed).
exists bs,tx,arr,extra,H,Old;exact(seeded_clock 2 s _ _ _ _ _ _ Seed).
Qed.
Theorem system_merge_work:covered_starts(fun _ _ s0 k=>forall sys s,reached Qz15.entry_call(set_clock k s0) sys_body sys ->reached sys_body sys merge_program s ->
Qz119.work_at s merge_program merge_heap_price).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts system_merge_seeded)).
intros input ctxt s0 k (Facts & Seeds) sys s Root At.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Seeds sys s Root At)as(bs & tx & arr & extra & H & Old & hp & old & others & Src & bw & ow & T & F & _).
exact(merge_heap_work (set_clock k s0) s hp _ bs tx arr old others Src bw ow M (reached_trans _ _ _ _ _ _ Root At) T F).
Qed.
End Facts.
End Qz4099.

Module Qz409a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz7b0 Qz7b1 Qz2ab Qz9f1 Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz3fc7.
Import Qz3fb7.
Import Qz4088 Qz3ff6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * The part of update_builder_from_tx over the storage tables, inside one system call *)
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_tail_cut:
forallb(cut_entry sys_merge_mark tail_mark below_prep)(functions guestAst)=true /\
before_cut sys_merge_mark tail_mark below_prep sys_body=true /\
before_cut sys_merge_mark tail_mark below_prep storage_outer_tail=false /\
guest_sites sys_merge_mark sys_body=[system_incorporate_then_mark;system_incorporate_then_mark].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_tail_rest:exists q,system_incorporate_then_mark=Seq system_incorporate_call q /\excludes_site tail_mark below_prep q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque storage_outer_tail prep_storage_scan account_scan_body excludes_site system_incorporate_then_mark.
Local Ltac dec_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem sys_tail_origin {F}(sys st:state 64 F):
code sys=guest_table ->reached sys_body sys storage_outer_tail st ->
exists inc b first z,reached sys_body sys system_incorporate_then_mark inc /\reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\reached builder_incorporation_call b storage_outer_tail z /\st=z.
Proof.
intros C R;destruct sys_tail_cut as(Closed & Root & Bad & Only);destruct tail_site_marks as(_ & N1 & N2).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad R)as(p & inc & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=system_incorporate_then_mark)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(path_code _ _ C _ _ Seen)as Ci.
destruct sys_tail_rest as(q0 & Shape0 & X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E & _)|[Path1|(t0 & Et0 & Later0)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_tail t0 st q0 (none_code_tail _ _ _ Ci Et0) X0 Later0). }
clear Path;rename Path1 into Path.
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(storage_outer_tail=system_incorporate_call)in E;rewrite <-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct tail_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_tail t st q (none_code_tail _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(storage_outer_tail=builder_incorporation_call)in E;rewrite <-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_tail _ _ _ Cf tail_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(tail_self z st (none_code_tail _ _ _ Cf Ez) In5).
Qed.
End Qz409a.

Module Qz409b.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz1db Qz250 Qz1d1 Qz4b6 Qz30f.
Import words alignment.
Import SourceSemantics.
Import Qz2ef Qz459 Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz150d Qz1752 Qz1753 Qzd6a Qza16 Qz248.
Import Qz3ce Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz250 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz2c1 Qza14.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz3b79 Qzffd Qz86f Qzde2.
Import finite_map alist.
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Import HostMemory.
Import Qz30f1 Qz19c4.
Import Qz1865 Qz1bd Qza0c Qz819 Qz3c6 Qz1855 Qz2ab Qz250 Qz24e Qzdaa Qza14 Qza0 Qzfff.
Import Qz9b.
Import Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c Qz3b8d.
Import Qz37e3.
Import Qz147f Qz1480 Qz1481 Qz1482 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz2ab8.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz3fc7 Qz3fbb.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3fb9 Qz3fc8 Qz3ff1 Qz3ff4 Qz3ff5 Qz3ff6.
Import Basic Ast HostMemory.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Import Qz3ff7.
Import panSem.
Import panProps.
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.
Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.
Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz124 Qz125 Qz116 Qz1ec Qz1f2 Qz1f4 Qz2b0 Qz2b2 Qz147e Qz2aa Qz2af Qz1d1 Qz1c0 Qz1bd Qz9c Qz2a6 Qz1480 Qz1481 Qz2b3 Qz1482 Qz1678 Qz2b5 Qz4001.
Import Qz2ef Qz4081 Qz4084.
Import Qz4085 Qz4087 Qz7b1 Qz7b0 Qz4088.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8d Qz3fb3 Qz4007 Qz3f6c Qz3f6d Qz408c.

Import Qza0 Qz3fba Qz1e2 Qz1dd Qz408f.
Import Qz409a Qz408d Qz408e Qz4090 Qz4091 Qz4085 Qz408c Qz3ff8 Qz3ff7 Qz3ff5 Qz3ff4 Qz3ff1 Qz3ff6 Qz3f6e Qz3fb9 Qz2e33 Qz2e32 Qz3f6d Qz3f6c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
(** * update_builder_from_tx inside one system call *)
Definition outer_ready {F}(z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot z tx 32 out /\leaf_table_slot z out 24 c /\w2n c<=2097152.
Lemma owned_outer (z:S)bs tx msg fence first owns:runtime_tables_owning z bs tx msg fence first owns ->outer_ready z.
Proof.
intros(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot z tx 32(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(single_entries z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|exact Le]]].
Qed.
Lemma outer_clock {F}(c:N)(z:state 64 F):outer_ready(more_clock c z) ->outer_ready z.
Proof. exact(fun H=>H). Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from Qz15.entry_call start(lower+1).
Hypothesis P:saved_pair_words Qz15.entry_call start(lower+1).
Hypothesis Seeds:payment_seeds start(lower+1).
Hypothesis Txs:later_transaction_returns start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D).
Theorem system_accounts sys0 inc (b:S):reached Qz15.entry_call start sys_body sys0 ->reached sys_body sys0 system_incorporate_then_mark inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(system_merge_facts input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)
as(sys & out & packet & bs & pl & rows & n & bo & arr & _ & _ & _ & (tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts)).
cbv zeta in Facts.
do 41 (let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_ & _ & initialX & _ & _ & _ & _ & _ & _ & Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem system_outer sys0 (z:S):reached Qz15.entry_call start sys_body sys0 ->reached sys_body sys0 storage_outer_tail z ->lower+1+1<=clock z ->outer_ready z.
Proof.
intros Root0 At Time.
pose proof(declaration_base _ _ _ D)as Base.
destruct(sys_tail_origin sys0 z(path_code _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3.
destruct(system_merge_facts input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys & out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys system_incorporate_call inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)
as(tx & msg & fence & first & h0 & outer & sources & _ & (owns & Tabs) & _).
exact(owned_outer z1 bs tx msg fence first owns Tabs).
Qed.
End At.
Theorem system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached Qz15.entry_call(set_clock k s0)sys_body sys ->
(forall inc (b:S),reached sys_body sys system_incorporate_then_mark inc ->reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_at b) /\
(forall z,reached sys_body sys storage_outer_tail z ->outer_ready z) /\
(forall st,reached sys_body sys builder_storage_scan st ->bounded_count_at st(strlit "inner")inner_limit)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _(covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order(set_clock(k+2)s0)M B(live_saved_pairs_sound _(proj1 M)Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split;[|split].
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 inc)(more_clock 2 b)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ Route)(more_reached 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(outer_clock 2 z(system_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 z)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ At)(N.le_add_l _ _))).
- intros st At.
exact(sys_inner_count input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 st)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ At)(N.le_add_l _ _)).
Qed.
Definition system_tail:N:=tail_cost storage_row_price 2097152 inner_limit.
Lemma system_tail_mono m:m<=2097152 ->tail_cost storage_row_price m inner_limit<=system_tail.
Proof. intro L;unfold system_tail,tail_cost;pose proof(N.mul_le_mono_l m 2097152(statement_steps outer_loop+row_cost storage_row_price inner_limit)L);lia. Qed.
Definition system_builder_literal:N:=Eval vm_compute in builder_paid_price system_tail.
Lemma system_builder_literal_eq:builder_paid_price system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->paid_at C s p b ->paid_at C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached Qz15.entry_call(set_clock k s0)sys_body sys ->
returns_paid storage_rate sys_body sys(function_body guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ system_tables storage_row_rate))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys builder_program s)in At;change(paid_at storage_rate s builder_program system_builder_literal).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer & Inner).
destruct(system_builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
destruct(Outer z Az)as(tx & out & c & Ts & Slot & Cell & Le).
refine(paid_more storage_rate z _ _ _(system_tail_mono(w2n c)Le)_).
refine(tail_paid storage_rate z storage_row_price tx out c inner_limit Mz Hz _ Ts Slot Cell _).
- exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
- intros st Rs;exact(Inner st(reached_trans _ _ _ _ _ _ Az Rs)).
Qed.
End Qz409b.

Module Qz409c.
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
Import Qzd Qzf Qz1d0 Qzca8 Qz208 Qzeb Qz6f Qza1 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Import Qz19c1 Qzc94 Qzc8e Qza14 Qz6c5 Qz70 Qz30c Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e Qz3ce.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz1db Qz250 Qz1d1 Qz4b6 Qz30f.
Import words alignment.
Import SourceSemantics.
Import Qz2ef Qz459 Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz150d Qz1752 Qz1753 Qzd6a Qza16 Qz248.
Import Qz3ce Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz250 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz2c1 Qza14.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Import Qz3b79 Qzffd Qz86f Qzde2.
Import finite_map alist.
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Import HostMemory.
Import Qz30f1 Qz19c4.
Import Qz1865 Qz1bd Qza0c Qz819 Qz3c6 Qz1855 Qz2ab Qz250 Qz24e Qzdaa Qza14 Qza0 Qzfff.
Import Qz9b.
Import Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Qz2c1 Qzc93 Qz12c Qz10e2 Qz1d1 Qz1e Qz95b Qz348 Qz2ef Qz110f Qz1d0 Qz1104 Qz3479 Qzc41 Qz1db Qzf Qz15 Qzbfd Qz3d5 Qz1e2 Qzffe Qz110c.
Import Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz1e3 Qz7ce.
Import Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qz19bd Qz114a Qz184e Qz50f Qz30c Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz15af.
Import Qz19a8 Qz1a5f Qz3763.
Import Qz2e75 Qz1569 Qz145a Qz1f0b Qz1513 Qz1cd1 Qz3173 Qz10f8.
Import Qz3764.
Import Qz2791 Qz2790 Qzffd Qzc94 Qz3765 Qz37e4 Qz37ec Qz3b79 Qz3b8e Qz3b8c Qz3b8d.
Import Qz37e3.
Import Qz147f Qz1480 Qz1481 Qz1482 Qz2aa Qz2b2 Qzf20 Qz89e Qzc45 Qzd7b Qz848 Qza12 Qzd81 Qz3d88.
Import Qz3e1f Qz3fb7 Qz3fb8.
Import Qz801 Qzfb9 Qz1678 Qz3fb6 Qz26d2 Qz2135 Qz26d5 Qz3fc6 Qz3fc7 Qz3fbb.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3fb9 Qz3fc8 Qz3ff1 Qz3ff4 Qz3ff5 Qz3ff6.
Import Basic Ast HostMemory.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Import Qz3ff7.
Import panSem.
Import panProps.
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.
Import Qz21f Qz84 Qza8 Qz20e.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d.
Import Qz26c Qz26b Qz264 Qz26d.
Import Qz1fd.
Import Qz272 Qz298.
Import Qz299 Qz286.
Import Qz29f Qz76 Qz12c.
Import Qz147f Qz6d1 Qz77f Qz751 Qz73f Qz2a0.
Import Qz650 Qz119.
Import Qz3f71 Qz381 Qz382 Qz432 Qz5d8 Qz1d0 Qz1e3 Qza Qz6f Qzed Qzaf Qz8e Qzc1 Qz70 Qz2e9 Qz383 Qz212 Qz284 Qz9b Qzb0 Qz159 Qz29c Qz3f70.
Import Qz257 Qz3f73 Qz1857 Qzc8c Qz309 Qz30a Qz306 Qz248 Qz633.
Import Classical.
Import Qz124 Qz125 Qz116 Qz1ec Qz1f2 Qz1f4 Qz2b0 Qz2b2 Qz147e Qz2aa Qz2af Qz1d1 Qz1c0 Qz1bd Qz9c Qz2a6 Qz1480 Qz1481 Qz2b3 Qz1482 Qz1678 Qz2b5 Qz4001.
Import Qz2ef Qz4081 Qz4084.
Import Qz4085 Qz4087 Qz7b1 Qz7b0 Qz4088.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8d Qz3fb3 Qz4007 Qz3f6c Qz3f6d Qz408c.

Import Qza0 Qz3fba Qz1e2 Qz1dd Qz408f.
Import Qz409a Qz408d Qz408e Qz4090 Qz4091 Qz4085 Qz408c Qz3ff8 Qz3ff7 Qz3ff5 Qz3ff4 Qz3ff1 Qz3ff6 Qz3f6e Qz3fb9 Qz2e33 Qz2e32 Qz3f6d Qz3f6c.
Import Qz409b.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
(** * The premise system_builder_paid of the SystemCall phase *)
Example system_builder_fits:system_builder_literal<=Qz4053.system_builder_flat.
Proof. vm_compute;discriminate. Qed.
Theorem system_builder_paid_holds:Qz4053.system_builder_paid.
Proof.
refine(covered_map _ _ _ system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(rate_at storage_rate Qz4042.heap_rate s _ _ _ _ Ms Hs(paid_more storage_rate s _ _ _ system_builder_fits(H sys Root s At Ms Hs))).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
End Qz409c.

Module Qz409d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.
Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1855 Qz2ab Qz250 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757 Qz1755.
Import Qz185a Qz10c0.
Import Qz3119.
Import Qz1dd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz37db Qz37c8 Qz13fc Qza01.
Import Qz37dc Qz3706 Qz3765 Qz36d5 Qz2bc3 Qz2bb2 Qz2b8e Qz2bc2 Qz3173 Qz30e3 Qz1cd5 Qz37b8 Qz379d Qz3705 Qz13fa Qz1847 Qzd71 Qz354d Qz1459 Qz157b Qz130e.
Import Qz116e Qz1518 Qz45f Qz26 Qz2bae Qz3306 Qz2ba5 Qz19ba Qz7ce.
Import Qz37e4 Qz37e6 Qz370b Qz3745 Qzc46 Qz2be.
Import Qzc94 Qz19bd Qz10f8 Qz114a Qz184e Qz50f Qz1712 Qz9b0 Qz342 Qzd02 Qz9af Qzcac Qz84f Qz257 Qzcf0.
Import Qz1cd1 Qz15af.
Import Qz37eb Qz37ec Qz37ea Qz37e8 Qz36df Qz19a8 Qz1a5f Qz3763 Qz37ca Qzff3 Qz34b Qz96 Qz1864 Qz10d3 Qz3764.
Import Qz3852 Qz3853 Qz3854 Qz3846 Qz3856 Qz2d8a Qzcf9 Qz2d87.
Import Qz389c.
Import Qz3896.
Import Qz385a.
Import Qz389e.
Import Qz394c Qz1e33 Qz30c.
Import Qz1e3.
Import Qz38a4 Qz2df9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import Qz15 Qzf Qz7ca Qz1e Qz12c Qz1d1 Qzcf0 Qz150d Qz1864 Qz32e0 Qz1e2 Qz1db Qz348 Qz1d0 Qza0 Qzfff Qz7b0 Qz30f0 Qz19ba Qz3119 Qz3489 Qz348a Qz3498 Qz2ded Qz38a6 Qz388a Qz38a7 Qz38a9.
Import Qz37b8 Qz2d8a Qz45f Qz26 Qz2ef Qz3939 Qz393a Qz393c Qz37ec Qz3856 Qz37dd Qz37db Qz37c8 Qz15af Qz37ea Qz10d3 Qz36df.
Import Qz394f Qz3852 Qz383a Qz3357.
Import Qz3979 Qz3978 Qz395d Qz395e Qz394e Qz3957 Qz395a Qz397a Qz397b Qz397c Qz3871 Qz388d Qz385a Qz37e2 Qz37e1 Qz3857 Qz395c Qz19c5 Qz9ab Qz309 Qz37e3 Qz1865 Qz1839 Qz3479 Qz3478 Qz389e Qz1866.
Import Qz2df9 Qz397d Qz399b Qz399a Qz3aa0 Qz3992 Qz3950 Qz394d Qz3a9f.
Import Qz3c7e Qz3c7f Qz318d Qz31c0 Qz34b.
Import Qz3c80 Qz3c81 Qz393d Qz394b Qz3b79 Qz3b8d Qz3b8f Qz3c7c Qz1513 Qz398f Qz3c74 Qz9e8 Qz3c82.
Import Qz3d55 Qz3d56 Qz3d73 Qz3d87 Qz3d88 Qz3476 Qz3c6a Qz3dc8 Qz3e1d Qz1b41 Qz31a0.
Import Qz3e1e Qz3e1f.
Import Qz3117.
Import Qz2e73.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz348c Qz1f70 Qz1a5c Qz2ac3 Qz2a32.
Import Qz2de9 Qz2df9 Qz348d.
Import Qz348a Qz3497 Qz3492 Qz3491 Qz30f0.
Import Qz3767.
Import Qz3119.
Import Qz3768 Qz3941 Qz393d Qz2791.
Import Qzdfe Qz2004 Qz2d8b Qz2d8c Qzd7d Qz18c4 Qz190f Qz18c8 Qz2d8d Qz2dc7 Qzd80 Qzfff Qz2dd0 Qz2dc8 Qz10be Qz19c3 Qz3c6 Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz258 ProtectedGlobal Qz7a5 Qz45f Qz182e Qz13fc Qz182f Qzdfc Qze0d Qz80b Qzd Qz1830 Qza1 Qz156d Qz174e Qzbfc Qz1836 Qz1831 Qz1d1 Qz3d5 Qz157b Qzaf Qzb0 Qz1e2 Qz1758 Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a Qz188b Qz188c Qz1883 Qz1887 Qz1dc Qz24e Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14 Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be Qz18a0 Qz188f Qz1d5 Qz18a1 Qz1485 Qz18a4 Qzff3 Qz1862 Qz150d Qz1db Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz9ab Qz2d1b Qz2d1c Qz1580 Qzd02 Qz2d1d Qz1757 Qz348 Qz250 Qz19a8 Qz184e Qzd73 Qzcfb Qzcf0 Qz1865 Qz18b2 Qz186a Qz187d Qz187e Qz1874 Qz18a5 Qz189a Qz2d1e Qz18b1 Qz2d5f Qz19ba Qz2d4a Qz2d56 Qzc8f Qz3ce Qz208 Qz2d5c Qz19bf Qz2d71 Qz2d73 Qz2d72 Qz1e3c Qz1e3d Qz1e47 Qz2d83 Qz10f8 Qz2dd3 Qz2dd6 Qz2ddc Qz19bc Qz2d8a Qz17fa Qz2ddd Qz19c4 Qz18d5 Qz190e Qz377 Qz7b1 Qz18cf Qz2d6e Qz2d74 Qz2de2 Qz2de3 Qz7b0 Qz2de4 Qz1ffc Qz1e5c Qz876 Qz2d7a Qz2d7c Qz18dd Qz222b Qz15cb Qz34b Qz2de5 Qz2005 Qz2d81 Qz19c0 Qzc44 Qz2d7d Qz2d7f Qz2d80 Qz2225 Qz2d5a Qz19bb Qze0e Qzff8 Qz2228 Qz30f Qzd9f Qzd6c Qz222a Qz2d20 Qz1866 Qz2d58 Qz2d57 Qzd83 Qzd14 Qz2d47 Qz2d59 Qz1812 Qz1754 Qzcf9 Qz15ac Qz19be Qz1753 Qzd35 Qz50a Qz9c9 Qzc7 Qz822 Qza16 Qz1577 Qz1567 Qzd8c Qz9a8 Qz9a9 Qz158d Qzd0f Qz9a7 Qz849 Qzd8b Qzd7a Qzd8a Qzd97 Qza0c Qz1576 Qzd81 Qza0f Qz987 Qz988 Qzd69 Qzd71 Qzf12 Qzc4 Qza2a Qzb48 Qzb49 Qzb33 Qz7b4 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz432 Qz5d4 Qz5d6 Qz84f Qz9b1 Qz34e Qz7ad Qz9c8 Qz11 Qz9d4 Qz9dd Qz4b5 Qz509 Qz306 Qz462 Qz9e1 Qz847 Qz7f3 Qz459 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza1e Qza1f Qza20 Qza29 Qza17 Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8c Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf Qzcbd Qzcc0 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qzce5 Qzce8 Qzce7 Qzceb Qzcf1 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f Qzd5d Qzd5b Qzd60 Qzd72 Qzcfa Qzcef Qzd74 Qzd76 Qz81b Qza11 Qz1df3 Qz2d7e Qz2d10 Qz2217 Qz1847 Qzd44 Qz2226 Qz953 Qzd37 Qz1752 Qz150c Qz1488 Qz24f Qz157a Qzb1 Qz2d24 Qz2d25 Qz2d6f Qz2de6 Qz2d14 Qz2d3d Qz2d0d Qz2d5b Qz2d5d Qz2d5e Qz16e4 Qzca2 Qz221b Qz8b Qz3cc Qz3ca Qz3c3 Qz3bc Qz2d55 Qz221d Qz221e Qz2219 Qz5f7 Qz5f0 Qz2223 Qz7cd Qz2d53 Qz469 Qz464 Qz197 Qz2d6d Qz2d60 Qz958 Qz256 Qz2de7 Qz2d70 Qzca8 Qzeb Qz6f Qz19c1 Qz6c5 Qz70 Qz2790 Qz1833.
Import Qz2dea Qz2d6b Qz248 Qz19a3 Qz157f Qz351 Qz342 Qz50f Qzc94 Qz19bd Qz114a Qzc91 Qz9b0 Qz4b6 Qz1832 Qzffe Qz5f6 Qz2224 Qz5f5 Qz221f Qz5e4 Qzc8e Qz174f Qz17f4 Qz37db.
Import Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz3f6e Qzb4d Qz1837 Qz5e9 Qz2d69 Qz2d6a Qz3c6a Qz3dc8 Qz3e1d Qz3c7f Qz87a Qz87e Qz1e33 Qz3e1e Qz394b Qz633 Qz7ca Qz30c.
Import Qz3f6f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
(** * The number of listed addresses and of listed storage keys of a transaction, on every covered start *)
Import Qz342 Qz1e3 Qz3f71 Qz3f72 Qz3faf Qz3fb0 Qz3fae Qz4006 Qz4021 Qz4042 Qz5f3 Qz29c Qz8e.
Import Qz4001 Qz4004 Qz4005 Qz4023 Qz4024 Qz3fe5 Qz3f99 Qz2e34 Qz3f8d Qz4043 Qz4046 Qz404c Qz1e2 Qz208 Qzfc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import Qz4052 Qz7cd Qzaf Qz87a Qz4002 Qz248.
Import Qz4053 Qz4055 Qz4057.
Import Qz4058 Qz406b Qz406d Qz406f Qz407f Qz4080.
Import Qz206 Qz4039 Qz2e33 Qz3f6c Qz3f6d Qz4091 Qz4099 Qz409c Qz784.
(** * All phases of the next certificate, from the premises that are still open
    Attempt and Withdrawals are theorems of another branch (IRGasAttemptPhase.heap_attempt_phase and IRGasWithdrawalPhase.withdrawal_phase); here they are premises with their literals. *)
Theorem builder_delivered:builder_paid.
Proof. exact(transaction_builder_paid covered_facts covered_histories). Qed.
Theorem system_merge_delivered:system_merge_priced.
Proof.
refine(covered_map _ _ _(system_merge_work covered_facts covered_histories)).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Definition attempt_price:N:=101152278653741003748579600718163.
Definition withdrawals_price:N:=801063258182661370876543165029.
Definition joined_prices (block:N):prices:=
replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced(replaced fourth_prices
PayloadTrie trie_price)Header payload_price)Block block)Attempt attempt_price)
AccessList scanned_literal)Withdrawals withdrawals_price)
AccessCheck checked_cap)StateRoot paid_root_price)
SystemCall system_price)Requests requests_price)Transactions transactions_price.
Theorem joined_phases block:
phase_ok Attempt attempt_price ->phase_ok Withdrawals withdrawals_price ->phase_ok Block block ->
budget_inside frame_iteration destroy_program destroy_given ->destroys_outside ->blob_price_fine ->phases_ok (joined_prices block).
Proof.
intros At Wd Bk In Out Blob.
pose proof(destroy_everywhere In Out)as D.
unfold joined_prices.
refine(replace_phase _ _ _ _(transactions_phase D Blob builder_delivered)).
refine(replace_phase _ _ _ _(requests_phase D Blob system_merge_delivered system_builder_paid_holds)).
refine(replace_phase _ _ _ _(system_phase D Blob system_merge_delivered system_builder_paid_holds)).
refine(replace_phase _ _ _ _ paid_root_phase).
refine(replace_phase _ _ _ _ access_check_scanned).
refine(replace_phase _ _ _ _ Wd).
refine(replace_phase _ _ _ _ access_list_scanned).
refine(replace_phase _ _ _ _ At).
refine(replace_phase _ _ _ _ Bk).
refine(replace_phase _ _ _ _ sharp_header_phase).
exact(replace_phase _ _ _ fourth_phases sharp_trie_phase).
Qed.
(** ** The sum: everything but Block, which adds its own price once *)


Definition value_at (ph:phase):N:=joined_prices 0 ph.






(** The work of a covered run of the guest, as the certificate takes it. *)
End Qz409d.

Module Qz409e.
Import NArith Lia.
Local Open Scope N_scope.

(* The same radix recurrence covers the 32 and 64 bit loops and the
   single-digit divisor path of divmnu. The high part is already read. *)
Definition division_prefix (a d base q r:N) :=
r<d /\ a/base = d*q+r.

Lemma division_start a d base hi :
hi < d -> a/base = hi -> division_prefix a d base 0 hi.
Proof. unfold division_prefix. intros;rewrite N.mul_0_r;auto. Qed.

Lemma division_digit a d b radix q r digit k rem :
b<>0 -> radix<>0 ->
division_prefix a d (b*radix) q r ->
digit = (a/b) mod radix ->
radix*r+digit = d*k+rem -> rem < d ->
division_prefix a d b (radix*q+k) rem.
Proof.
intros B R [_ H] -> V L. split;[exact L|].
rewrite <- N.Div0.div_div in H.
pose proof (N.div_mod (a/b) radix R) as D. rewrite H in D. nia.
Qed.

Lemma division_bit a d b q r bit :
b<>0 -> division_prefix a d (b*2) q r -> bit=(a/b) mod 2 ->
let t:=2*r+bit in
if d<=?t then division_prefix a d b (2*q+1) (t-d)
else division_prefix a d b (2*q) t.
Proof.
intros B P E t.
assert (T:t<2*d).
{ unfold t. destruct P. rewrite E. pose proof (N.mod_lt (a/b) 2 ltac:(lia)). lia. }
destruct (d<=?t) eqn:C.
- apply N.leb_le in C. apply (division_digit a d b 2 q r bit _ _ B ltac:(lia) P E);unfold t in *;lia.
- apply N.leb_gt in C. rewrite <- (N.add_0_r (2*q)).
apply (division_digit a d b 2 q r bit _ _ B ltac:(lia) P E);unfold t in *;lia.
Qed.

Lemma division_read a d q r :
division_prefix a d 1 q r -> a/d=q /\ a mod d=r.
Proof.
intros [R H]. rewrite N.div_1_r in H.
split;symmetry;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.

(* For a two-digit divisor, the correction loop compares against the
   entire divisor. Its final estimate needs no add-back. *)
Definition estimate (base hi lo top next q r:N) :=
hi = q*top+r /\ hi*base+lo < (q+1)*(top*base+next).

Lemma estimate_seed base hi lo top next q r :
lo<base -> hi=q*top+r -> r<top -> estimate base hi lo top next q r.
Proof.
intros L H R. split;[exact H|].
assert (T:hi+1 <= (q+1)*top) by nia.
pose proof (N.mul_le_mono_r _ _ base T). nia.
Qed.

Lemma estimate_cap base hi lo top next r :
hi=(base-1)*top+r -> hi*base+lo < base*(top*base+next) ->
estimate base hi lo top next (base-1) r.
Proof. unfold estimate. intros. split;[assumption|]. replace (base-1+1) with base by nia. assumption. Qed.

Lemma estimate_decrement base hi lo top next q r :
estimate base hi lo top next q r -> r*base+lo<q*next ->
estimate base hi lo top next (q-1) (r+top).
Proof.
intros [E H] G. assert (0<q) by nia.
split;[nia|]. rewrite N.sub_add by lia. rewrite E. nia.
Qed.

Lemma estimate_done base hi lo top next q r :
next<base -> q<base -> estimate base hi lo top next q r ->
(base<=r \/ q*next<=r*base+lo) ->
(hi*base+lo)/(top*base+next) = q.
Proof.
intros Nxt Q [E H] F.
assert (A:q*next<=r*base+lo) by (destruct F;nia).
assert (B:q*(top*base+next)<=hi*base+lo) by (rewrite E;nia).
symmetry. apply N.div_unique with (r:=hi*base+lo-q*(top*base+next));nia.
Qed.
End Qz409e.

Module Qz409f.
Import NArith Lia.
Import Qz409e.
Local Open Scope N_scope.

(* One two-digit divisor, three-digit dividend. The candidate must
   fit one digit even when the top digits agree. *)
Definition trial (b hi lo t v q r:N) :=
estimate b hi lo t v q r /\ q<b /\ r<2*b.

Lemma trial_max b hi lo t v :
0<b -> t<b -> v<b -> hi<b*t+v -> lo<b -> b*t<=hi ->
trial b hi lo t v (b-1) (hi-(b-1)*t).
Proof.
intros. split;[apply estimate_cap|split];nia.
Qed.

Lemma trial_div b hi lo t v q r :
t<b -> lo<b -> hi<b*t -> division_prefix hi t 1 q r ->
trial b hi lo t v q r.
Proof.
intros T L H [R E]. rewrite N.div_1_r in E.
split;[apply estimate_seed;nia|split;nia].
Qed.

Lemma trial_step b hi lo t v q r :
t<b -> r<b -> r*b+lo<q*v -> trial b hi lo t v q r ->
q<>0 /\ trial b hi lo t v (q-1) (r+t).
Proof.
intros T R H [E [Q B]]. split;[nia|]. split;[apply estimate_decrement;assumption|split;lia].
Qed.

Lemma trial_correct b hi lo t v q r :
v<b -> trial b hi lo t v q r ->
(b<=r \/ q*v<=r*b+lo) ->
let x:=hi*b+lo in let d:=t*b+v in
division_prefix x d 1 q (x-q*d).
Proof.
intros V [E [Q R]] End x d.
assert (D:0<d) by (unfold d;destruct E;nia).
assert (K:x/d=q) by exact(estimate_done _ _ _ _ _ _ _ V Q E End).
pose proof (N.div_mod x d ltac:(lia)) as A. rewrite K in A.
pose proof (N.mod_lt x d ltac:(lia)).
unfold division_prefix. rewrite N.div_1_r, (N.mul_comm q d). replace (x-d*q) with (x mod d);[auto|]. rewrite A at 2. rewrite N.add_comm,N.add_sub. reflexivity.
Qed.

(* For each digit the borrow is the unique high part such that
   the low digit plus the quantity subtracted reconstruct the input. *)
Definition borrow (b u p k out next:N) :=
out<b /\ u+next*b=out+p+k.
Lemma subtract_pair b x y z u v q a c k h :
0<b -> z<b -> u<b -> v<b ->
borrow b x (q*u) 0 a k -> borrow b y (q*v) k c h ->
division_prefix ((z*b+y)*b+x) (v*b+u) 1 q ( (z*b+y)*b+x-q*(v*b+u) ) ->
z=h /\ division_prefix ((z*b+y)*b+x) (v*b+u) 1 q (c*b+a).
Proof.
intros B Z U V [A K] [C H] [R E]. rewrite N.div_1_r in E.
assert (F:(z*b+y)*b+x+h*b*b=q*(v*b+u)+c*b+a+z*b*b).
{ pose proof (f_equal (fun n=>n*b) H) as M. cbv beta in M. nia. }
assert (P:c*b+a<b*b) by nia.
assert (L:h<=z).
{ destruct(N.le_gt_cases h z);[assumption|].
assert ((z+1)*(b*b)<=h*(b*b)) by (apply N.mul_le_mono_r;lia). nia. }
assert (Bound:v*b+u<b*b) by nia.
assert (G:z<=h).
{ destruct(N.le_gt_cases z h);[assumption|].
assert ((h+1)*(b*b)<=z*(b*b)) by (apply N.mul_le_mono_r;lia). nia. }
assert (z=h) by lia. subst z. split;[reflexivity|]. unfold division_prefix. rewrite N.div_1_r. split;nia.
Qed.
End Qz409f.

Module Qz40a0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import Qz11b Qz409f.
Open Scope N_scope.

Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Lemma word_hi (w:word 64): w2n w/B < B.
Proof. apply N.Div0.div_lt_upper_bound. exact(w2n_lt w). Qed.
Lemma shr_hi (w:word 64):w2n (word_lsr w 32)=w2n w/B.
Proof.
rewrite word_lsr_n2w_div,w2n_n2w. apply N.mod_small.
change (w2n w/B<W). pose proof (word_hi w). lia.
Qed.
Lemma signed_top (w:word 64):
w2n (word_asr w 32)=
if 9223372036854775808<=?w2n w then (W-B)+w2n w/B else w2n w/B.
Proof.
unfold word_asr. rewrite word_msb_w2n. change (INT_MIN 64) with 9223372036854775808.
destruct (9223372036854775808<=?w2n w);[|apply shr_hi].
unfold word_or. rewrite shr_hi.
change (w2n (n2w (N.lor ((B-1)*2^32) (w2n w/B)):word 64)=(W-B)+w2n w/B).
rewrite N.lor_comm,pack_lanes by apply word_hi.
rewrite w2n_n2w. change (dimword 64) with W. change ((B-1)*2^32) with (W-B).
rewrite N.mod_small;[lia|pose proof(word_hi w);lia].
Qed.
Lemma sub_wrap (x y:word 64):
w2n (x-y)%w+w2n y=w2n x \/ w2n (x-y)%w+w2n y=w2n x+W.
Proof.
assert (A:w2n(x-y)%w<W) by exact(w2n_lt (x-y)%w).
assert (C:w2n y<W) by exact(w2n_lt y).
pose proof (f_equal w2n (WORD_SUB_ADD x y)) as E.
unfold word_add in E. rewrite w2n_n2w in E. change (dimword 64) with W in E.
destruct (N.lt_ge_cases (w2n(x-y)%w+w2n y) W) as [L|L].
- left. rewrite N.mod_small in E by exact L. exact E.
- right. rewrite N.Div0.mod_eq in E.
assert ((w2n(x-y)%w+w2n y)/W=1).
{ symmetry. apply N.div_unique with (r:=w2n(x-y)%w+w2n y-W);lia. }
rewrite H in E. lia.
Qed.
Lemma borrow_digit (x k p y:word 64) q :
w2n x<B -> w2n k<=q -> q<B -> w2n p<=q*(B-1) -> w2n y=w2n p mod B ->
let t:=(x-k-y)%w in let next:=(word_lsr p 32-word_asr t 32)%w in
borrow B (w2n x) (w2n p) (w2n k) (w2n t mod B) (w2n next) /\ w2n next<=q.
Proof.
intros X K Q P Y t next.
assert (T:w2n t<W) by exact(w2n_lt t).
assert (A:w2n(x-k)%w<W) by exact(w2n_lt (x-k)%w).
assert (Nw:w2n next<W) by exact(w2n_lt next).
assert (L:w2n y<B) by (rewrite Y;apply N.mod_lt;lia).
assert (S:w2n t+w2n k+w2n y=w2n x \/ w2n t+w2n k+w2n y=w2n x+W).
{ pose proof (sub_wrap x k). pose proof (sub_wrap (x-k)%w y). unfold t in *. lia. }
pose proof (sub_wrap (word_lsr p 32) (word_asr t 32)) as E.
fold next in E. rewrite shr_hi,signed_top in E.
pose proof (N.div_mod (w2n p) B ltac:(lia)) as DP.
pose proof (N.div_mod (w2n t) B ltac:(lia)) as DT.
pose proof (N.mod_lt (w2n t) B ltac:(lia)) as MT.
pose proof (word_hi p) as HP.
assert (F:w2n x+w2n next*B=w2n t mod B+w2n p+w2n k).
{ destruct (N.leb_spec 9223372036854775808 (w2n t));destruct S;lia. }
unfold borrow. split;[auto|lia].
Qed.
End Qz40a0.

Module Qz40a1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import Qz1c35 Qz149 Qz40a0.
Open Scope N_scope.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition lo32 (x:word 64):=(x && n2w 4294967295)%w.
Lemma half_split x:
w2n x=B*w2n (word_lsr x 32)+w2n(lo32 x) /\ w2n(lo32 x)<B /\ w2n(word_lsr x 32)<B.
Proof.
rewrite shr_hi. unfold lo32,word_and. change (w2n(n2w 4294967295:word 64)) with (N.ones 32).
rewrite N.land_ones,w2n_n2w. change (dimword 64) with W. change (2^32) with B.
pose proof(N.mod_lt (w2n x) B ltac:(discriminate)) as L.
rewrite (N.mod_small _ W) by lia. split;[apply N.div_mod;discriminate|split;[exact L|apply word_hi]].
Qed.
Lemma limb_mul (x y:word 64):w2n x<B -> w2n y<B -> w2n(x*y)%w=w2n x*w2n y.
Proof.
intros. unfold word_mul. rewrite w2n_n2w. apply N.mod_small. change (dimword 64) with W. nia.
Qed.
Lemma shift_balance (x:word 64):
w2n(word_lsl x 32)+W*w2n(word_lsr x 32)=B*w2n x.
Proof.
rewrite shr_hi. change (w2n(n2w(w2n x*B):word 64)+W*(w2n x/B)=B*w2n x).
rewrite w2n_n2w. change (dimword 64) with W.
pose proof (N.div_mod (w2n x) B ltac:(discriminate)).
pose proof (N.mod_lt (w2n x) B ltac:(discriminate)).
replace (w2n x*B) with (B*(w2n x mod B)+(w2n x/B)*W) by lia.
rewrite N.Div0.mod_add,N.mod_small by lia. lia.
Qed.
Lemma carry_balance (a b r k:word 64):
word_add_carry a b (n2w 0)=(r,k) ->
w2n k<=1 /\ w2n r+W*w2n k=w2n a+w2n b.
Proof.
intros E. pose proof (add_limb_balance a b (n2w 0) r k ltac:(vm_compute;discriminate) E) as H.
change (w2n(n2w 0:word 64)) with 0 in H. rewrite N.add_0_r in H. exact H.
Qed.
Lemma exact_add (x y:word 64):w2n x+w2n y<W -> w2n(x+y)%w=w2n x+w2n y.
Proof. intros. unfold word_add. rewrite w2n_n2w. apply N.mod_small. assumption. Qed.
Theorem product_exact a b:
w2n(fst(product_words a b))+W*w2n(snd(product_words a b))=w2n a*w2n b.
Proof.
destruct (half_split a) as (A&AL&AH). destruct (half_split b) as (C&BL&BH).
unfold product_words. cbv zeta. fold (lo32 a) (lo32 b).
destruct (word_add_carry (lo32 a*word_lsr b 32)%w (word_lsr a 32*lo32 b)%w (n2w 0)) as [m k] eqn:M. cbv beta iota delta [fst snd].
destruct (word_add_carry (lo32 a*lo32 b)%w (word_lsl m 32) (n2w 0)) as [l e] eqn:L. cbv beta iota delta [fst snd].
destruct (carry_balance _ _ _ _ M) as [K Mid].
destruct (carry_balance _ _ _ _ L) as [E Low].
rewrite (limb_mul _ _ AL BH),(limb_mul _ _ AH BL) in Mid. rewrite (limb_mul _ _ AL BL) in Low.
pose proof (shift_balance m) as P.
assert (Sk:w2n(word_lsl k 32)=w2n k*B).
{ change (w2n(n2w(w2n k*B):word 64)=w2n k*B).
rewrite w2n_n2w,N.mod_small;[reflexivity|change (dimword 64) with W;lia]. }
assert (Val:w2n l+W*(w2n(word_lsr a 32)*w2n(word_lsr b 32)+
(w2n(word_lsr m 32)+(w2n k*B+w2n e)))=w2n a*w2n b).
{ rewrite A,C. nia. }
assert (X:w2n a<W) by exact(w2n_lt a).
assert (Y:w2n b<W) by exact(w2n_lt b).
rewrite (proj1 WORD_ADD_0).
assert (S1:w2n(word_lsl k 32+e)%w=w2n k*B+w2n e).
{ rewrite exact_add,Sk by (rewrite Sk;lia). reflexivity. }
assert (S2:w2n(word_lsr m 32+(word_lsl k 32+e))%w=w2n(word_lsr m 32)+(w2n k*B+w2n e)).
{ rewrite exact_add,S1 by (rewrite S1,shr_hi;pose proof(word_hi m);lia). reflexivity. }
rewrite exact_add;rewrite S2,(limb_mul _ _ AH BH);[exact Val|].
assert (w2n a*w2n b<W*W) by nia. lia.
Qed.
End Qz40a1.

Module Qz40a2.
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
Import Qz110 Qz1c35 Qz40a1.
Definition prod2 (a b:word 64):=panSem.RStruct [ValWord(fst(product_words a b));ValWord(snd(product_words a b))].
Definition prod4 (a b:word 64):=panSem.RStruct [ValWord(fst(product_words a b));ValWord(snd(product_words a b));zw;zw].
Lemma guest_mul64_exact {F} (s t:state 64 F) pc ls sh a w v :
lookup_code guest_table (strlit "mul64x64") [ValWord a;ValWord w]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=prod2 a w.
Proof.
unfold lookup_code;rewrite mul64_lookup;destruct (_ && _)%bool;[intros [= <- <- <-]|discriminate].
apply (evaluated_product_words _ _ a w);unfold has_word;change (locals (set_locals _ _)) with (FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord w));
repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma multiply_words {F} (s t:state 64 F) a w v :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some(word256 a) ->
FLOOKUP (locals s) (strlit "b")=Some(word256 w) ->
evaluate(function_body guestFn_u256_mul,s)=(Some(panSem.Return v),t) -> v=prod4 a w.
Proof.
intros C A B E;unfold function_body in E;cbn [guestFn_u256_mul body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(If ?g ?p _,_)] =>
assert (G:eval s g=Some(ValWord(n2w 1))) by (cbn [eval extra.OPT_MMAP];rewrite A,B;reflexivity);
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E;
change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true in E;
destruct (evaluate(p,s)) as [[res|] u] eqn:U end.
- injection E as -> _;destruct (returned_bind _ _ _ _ _ _ _ _ U) as (vs & pc & ls & sh & value & z & q & args & L & calc & R).
cbn [extra.OPT_MMAP eval] in args;rewrite A,B in args;injection args as <-.
rewrite C in L;pose proof (guest_mul64_exact (dec_clock s) z _ _ _ a w value L calc) as ->.
apply return_expr in R;cbn [eval extra.OPT_MMAP set_var set_locals locals] in R;rewrite FLOOKUP_UPDATE in R;injection R as <-;reflexivity.
- destruct (normal_bind _ _ _ _ _ _ _ U) as (vs & pc & ls & sh & value & z & q & args & L & calc & R & _).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;match type of R with context [eval ?st ?expr]=>destruct (eval st expr) end;[match type of R with context [if ?c then _ else _]=>destruct c end|];discriminate.
Qed.

Theorem small_product {F} (s t:state 64 F) a b v :
code s=guest_table ->
FLOOKUP (locals s) (strlit "a")=Some(word256 a) ->
FLOOKUP (locals s) (strlit "b")=Some(word256 b) ->
evaluate(function_body guestFn_u256_mul,s)=(Some(panSem.Return v),t) ->
w2n a*w2n b<18446744073709551616 -> v=word256(n2w(w2n a*w2n b)).
Proof.
intros C A B E L. rewrite (multiply_words _ _ _ _ _ C A B E).
pose proof(product_exact a b) as P.
assert (Z:snd(product_words a b)=n2w 0).
{ apply word_eq_w2n. change (w2n(n2w 0:word 64)) with 0. lia. }
assert (X:fst(product_words a b)=n2w(w2n a*w2n b)).
{ apply word_eq_w2n. rewrite Z in P. change (w2n(n2w 0:word 64)) with 0 in P.
rewrite w2n_n2w,N.mod_small by exact L. lia. }
unfold prod4. rewrite X,Z. reflexivity.
Qed.
End Qz40a2.

Module Qz40a3.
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
Import Qz110 Qz111 Qz1c35 Qz40a1 Qz40a2.
Import backend_common.
Local Opaque guest_table evaluate.
Local Abbreviation W := (18446744073709551616%N).
Definition four_value (a b c d:word 64):=w2n a+W*(w2n b+W*(w2n c+W*w2n d)).
Definition quad_value (a b c d:word 64):=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d].
Lemma mul_step {F} dst sh a b p (s t:state 64 F) out x y :
evaluate(DecCall dst sh (strlit "mul64x64") [a;b] p,s)=(Some(panSem.Return out),t) ->
code s=guest_table ->eval s a=Some(ValWord x) ->eval s b=Some(ValWord y) ->
exists z u:state 64 F,code z=guest_table /\ evaluate(p,set_var dst (prod2 x y) (set_locals (locals s) z))=(Some(panSem.Return out),u).
Proof.
intros E C A B;destruct (returned_bind _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & u & args & L & calc & R).
cbn [extra.OPT_MMAP] in args;rewrite A,B in args;injection args as <-.
rewrite C in L;pose proof (guest_mul64_exact (dec_clock s) z _ _ _ x y _ L calc) as ->.
exists z,u;split;[rewrite (evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Definition product_out (v:panSem.v 64) n :=
exists a b c d e f g h, v=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
four_value a b c d+W*W*W*W*four_value e f g h=n.
Lemma prod2_zero a : prod2 a (n2w 0)=zero128.
Proof.
pose proof (product_exact a (n2w 0)) as H. change(w2n(n2w 0:word 64)) with 0 in H.
assert (L:fst(product_words a (n2w 0))=n2w 0) by (apply word_eq_w2n;change(w2n(n2w 0:word 64)) with 0;lia).
assert (R:snd(product_words a (n2w 0))=n2w 0) by (apply word_eq_w2n;change(w2n(n2w 0:word 64)) with 0;lia).
unfold prod2. rewrite L,R. reflexivity.
Qed.
Local Opaque product_words word_add_carry.
Lemma prim_balance (a b:word 64) v :
pan_primop AddCarry [ValWord a;ValWord b;ValWord (n2w 0)]=Some v ->
exists r k,v=panSem.RStruct [ValWord r;ValWord k] /\ w2n k<=1 /\
w2n r+W*w2n k=w2n a+w2n b.
Proof.
intro Q. change ((let '(r,k):=word_add_carry a b (n2w 0) in Some(panSem.RStruct [ValWord r;ValWord k]))=Some v) in Q.
destruct (word_add_carry a b (n2w 0)) as [r k] eqn:K. injection Q as <-.
exists r,k. split;[reflexivity|exact(carry_balance _ _ _ _ K)].
Qed.
Lemma prim_low (a:word 64) v :
pan_primop AddCarry [ValWord a;ValWord (n2w 0);ValWord (n2w 0)]=Some v ->
v=panSem.RStruct [ValWord a;ValWord (n2w 0)].
Proof.
intros P. destruct (prim_balance _ _ _ P) as (r&k&->&K&L).
change(w2n(n2w 0:word 64)) with 0 in L.
assert (w2n a<W) by exact(w2n_lt a).
assert (r=a) by (apply word_eq_w2n;lia).
assert (k=n2w 0) by (apply word_eq_w2n;change(w2n(n2w 0:word 64)) with 0;lia).
subst;reflexivity.
Qed.
Lemma full_return {F} (s t:state 64 F) a b c d w v :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some (quad_value a b c d) ->
FLOOKUP (locals s) (strlit "b")=Some (word256 w) ->
evaluate(function_body guestFn_u256_mul_full,s)=(Some(panSem.Return v),t) ->
product_out v (four_value a b c d*w2n w).
Proof.
intros C A B E;unfold function_body in E;cbn [guestFn_u256_mul_full body] in E.
Ltac read_operand A B :=
cbn [eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with |- context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x|change q with y] end;
first [rewrite A|rewrite B];reflexivity.
Ltac launch_mul A B E :=
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
let D:=fresh "D" in
edestruct (mul_step _ _ _ _ _ _ _ _ _ _ E ltac:(cbn [set_var set_locals code];assumption)
ltac:(read_operand A B) ltac:(read_operand A B)) as (z & u & Cz & D);clear E;rename D into E.
do 16 launch_mul A B E.
rewrite !prod2_zero in E.
Ltac fullstep E :=
let D:=fresh "Rhs" in let E':=fresh "E'" in let P:=fresh "P" in
lazymatch type of E with
| evaluate(Dec _ _ _ _,_)=_ =>
destruct (returned_decl _ _ _ _ _ _ _ E) as (? & ? & D & E' & _);clear E;rename E' into E;injection D as <-
| evaluate(Seq (Assign _ _ _) _,_)=_ =>
destruct (after_assignment _ _ _ _ _ _ E) as (? & D & E');clear E;rename E' into E;injection D as <-
| evaluate(Seq (Primitive _ _ _) _,_)=_ =>
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (? & ? & D & P & E');clear E;rename E' into E;injection D as <-;
first [apply prim_low in P;subst | let K:=fresh "Carry" in let S:=fresh "Sum" in destruct (prim_balance _ _ _ P) as (?&?&->&K&S);clear P]
end.
repeat fullstep E.
apply return_expr in E;injection E as <-.
repeat rewrite (proj1 WORD_ADD_0) in *.
repeat rewrite (proj2 WORD_ADD_0) in *.
do 8 eexists. split;[reflexivity|].
repeat match goal with H:context[w2n (?p+?q)%w] |- _ =>
rewrite (exact_add p q) in H by lia end.
pose proof (product_exact a w) as A0. pose proof (product_exact b w) as A1.
pose proof (product_exact c w) as A2. pose proof (product_exact d w) as A3.
unfold four_value. change (w2n (n2w 0:word 64)) with 0.
rewrite !N.mul_add_distr_r. repeat rewrite <-N.mul_assoc. lia.
Qed.
End Qz40a3.

Module Qz40a4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz409e.
Import Qz11b.

Lemma bit_from_low h lo i :
i<32 -> (h*2^32+lo)/2^i mod 2 = lo/2^i mod 2.
Proof.
intros I. replace (h*2^32+lo) with (lo+(h*2^(31-i)*2)*2^i).
2:{ replace (h*2^(31-i)*2*2^i) with (h*2^(31-i+1+i))
by (rewrite !N.pow_add_r;change (2^1) with 2;ring).
replace (31-i+1+i) with 32 by lia. lia. }
rewrite N.div_add by (apply N.pow_nonzero;lia).
rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma joined_value (lo r u v:word 64) i :
i<32 -> w2n r<2^32 ->
wordLang.word_sh ast.Lsl r (w2n (n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo (w2n (n2w i:word 64))=Some v ->
w2n (word_or u (word_or (word_and v (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change (Some (word_lsl r 1)=Some u) in S. injection S as <-.
rewrite small_word in T by (unfold wrap;lia). unfold wordLang.word_sh in T.
replace (dimindex 64<=?i) with false in T by (symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change (Some (word_lsr lo i)=Some v) in T. injection T as <-.
replace (word_and (n2w 1) (word_1comp (n2w 0:word 64))) with (n2w 1:word 64) by (vm_compute;reflexivity).
assert (A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(below_wrap lo)].
assert (2^i<>0) by (apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt (w2n lo/2^i) 2 ltac:(lia)) as B.
rewrite <- (n2w_w2n r) at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change (w2n(n2w 0:word 64)) with 0.
change (w2n(n2w 1:word 64)) with (N.ones 1).
change (dimindex 64-1<?1) with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change (2^1) with 2. repeat (rewrite (small_word (w2n lo / 2^i mod 2)) by (unfold wrap in *;lia)). rewrite (small_word (w2n r * 2)) by (unfold wrap in *;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in *;lia). lia.
Qed.
Lemma q_push i q t :
0<i -> i<=32 -> q*2^i<2^32 ->
wordLang.word_sh ast.Lsl (n2w 1:word 64) (w2n (n2w(i-1):word 64))=Some t ->
word_or (n2w(q*2^i)) (word_or t (n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by (unfold wrap;lia).
apply left_shift in S;[subst t|lia]. rewrite word_lsl_n2w.
change (dimindex 64-1) with 63. destruct (N.ltb_spec 63 (i-1));[lia|].
assert (A:2^(i-1)<2^i) by (apply N.pow_lt_mono_r;lia).
assert (B:2^i<=2^32) by (apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change (w2n(n2w 0:word 64)) with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in *;lia).
rewrite n2w_w2n,small_word by(unfold wrap in *;lia). rewrite N.lor_comm. rewrite (pack_lanes _ q _ A).
replace (q*2^i) with (q*(2*2^(i-1))) by (rewrite <-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition divide_inputs (vs:list (panSem.v 64)) (_:world) :=
exists h l d, vs=[ValWord h;ValWord l;ValWord d] /\ w2n h<w2n d /\ w2n l<2^32 /\ w2n d<2^32.
Definition divide_result (vs:list (panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists h l d q r, vs=[ValWord h;ValWord l;ValWord d] /\ v=panSem.RStruct [ValWord q;ValWord r] /\
w'=w /\ division_prefix (w2n h*2^32+w2n l) (w2n d) 1 (w2n q) (w2n r).
Definition prefix_bits (lo d h:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=32 /\ division_prefix (w2n h*2^32+w2n lo) (w2n d) (2^i) q (w2n r) /\ q*2^i<2^32 /\
l=[(strlit "i",ValWord (n2w i));(strlit "r",ValWord r);(strlit "q",ValWord (n2w(q*2^i)));(strlit "hi",ValWord h);(strlit "lo",ValWord lo);(strlit "d",ValWord d)] /\u=w /\ a+100*i<=3300.
Theorem divide_value F:@spec_ok F (strlit "div64by32") (tracked divide_inputs 4000 divide_result).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil divide_decl eq_refl).
intros vs w kx kr Sh ((h&lo&d&->&H&L&D)&Hx&Hr). clear Sh.
unfold guestFn_div64by32;open_step;walk;try(apply Hx;unfold after in *;lia).
apply(open_loop (prefix_bits lo d h w)).
{ exists 32,0,h;split;[lia|]. split.
- apply division_start;[exact H|]. symmetry. apply N.div_unique with (r:=w2n lo);nia.
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a (i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
all: assert (I:i-1<32) by lia;
pose proof (joined_value lo r w0 w1 (i-1) I ltac:(pose proof(proj1 P);lia) Sh Sh0) as J;
remember (word_or w0 (word_or (word_and w1 (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) as t;
assert (Pow:2^i=2^(i-1)*2) by
(rewrite N.mul_comm,<-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof (division_bit _ _ _ _ _ _ (N.pow_nonzero 2 (i-1) ltac:(lia)) P' (eq_sym (bit_from_low (w2n h) (w2n lo) _ I))) as V;
cbv zeta in V;rewrite <- J in V.
+ apply word_test in H1. cbn [word_cmp] in H1. rewrite lower_iff in H1.
apply Bool.negb_true_iff,N.ltb_ge in H1.
rewrite (proj2 (N.leb_le _ _) H1) in V.
rewrite (q_push i q w2 H0 Le Low Sh1).
exists (i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
* assert (U:q<2^(32-i)).
{ apply N.mul_lt_mono_pos_r with (p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite <-N.pow_add_r. replace (32-i+i) with 32 by lia. exact Low. }
assert (W:2^32=2^(32-i)*2^i) by (rewrite <-N.pow_add_r;f_equal;lia).
pose proof (N.mul_le_mono_r _ _ (2^i) (ltac:(lia):q+1<=2^(32-i))). nia.
* split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
+ apply word_test_not in H1. cbn [word_cmp] in H1. rewrite lower_iff in H1.
apply Bool.negb_false_iff,N.ltb_lt in H1.
rewrite (proj2 (N.leb_gt _ _) H1) in V.
exists (i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace (2*q*2^(i-1)) with (q*2^i) by (rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. rewrite Qz4061.small_less in G by lia.
apply N.ltb_ge in G. assert (i=0) by lia. subst i.
split;[apply Hx;unfold after in *;lia|]. apply Hr;[unfold after in *;lia|].
exists h,lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in *;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End Qz40a4.

Module Qz40a5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz409e Qz40a4.
Definition radix32:N:=2^32.
Definition limb (a i:N) := a/radix32^i mod radix32.
Lemma limb_small a i:limb a i<radix32.
Proof. unfold limb. apply N.mod_lt;discriminate. Qed.

Lemma quotient_digit a d i q r c s :
division_prefix a d (radix32^(i+1)) q r ->
division_prefix (r*radix32+limb a i) d 1 c s ->
division_prefix a d (radix32^i) (radix32*q+c) s /\ limb (a/d) i=c.
Proof.
intros P S. assert (C:c<radix32).
{ destruct P as [R _]. destruct S as [_ H]. rewrite N.div_1_r in H.
pose proof (limb_small a i). nia. }
rewrite N.pow_add_r,N.pow_1_r in P.
assert (Next:division_prefix a d (radix32^i) (radix32*q+c) s).
{ apply (division_digit a d (radix32^i) radix32 q r (limb a i));try exact P;try reflexivity.
- apply N.pow_nonzero;discriminate.
- discriminate.
- destruct S as [_ E]. rewrite N.div_1_r in E. rewrite N.mul_comm. exact E.
- exact(proj1 S). }
split;[exact Next|]. destruct Next as [L E].
assert (Q:a/radix32^i/d=radix32*q+c) by (symmetry;apply N.div_unique with (r:=s);assumption).
unfold limb. rewrite N.Div0.div_div,(N.mul_comm d),<-N.Div0.div_div,Q.
rewrite N.add_comm,(N.mul_comm radix32),N.Div0.mod_add,N.mod_small by exact C. reflexivity.
Qed.

Definition cell (p:word 64) (i:N) := (p+n2w i*n2w 8)%w.
Definition digits_at (w:world) p a low high :=
forall i, low<=i -> i<high -> w2n(digit_at w p i)=limb a i.
Definition disjoint_digits (p q:word 64) :=
forall i j,i<8 -> j<8 -> cell p i<>cell q j.
Definition single_inputs a d (vs:list(panSem.v 64)) (w:world) :=
exists q r u m v,vs=[ValWord q;ValWord r;ValWord u;ValWord(n2w m);ValWord v;ValWord(n2w 1)] /\
m<=8 /\ a<radix32^m /\ 0<d /\ d<radix32 /\ w2n(word_at w v)=d /\ digits_at w u a 0 m /\
digits_at w q 0 m 8 /\ disjoint_digits q u /\ (forall i,i<8 -> r<>cell q i).
Definition single_result a d (vs:list(panSem.v 64)) (w0:world) (_:panSem.v 64) (w:world) :=
wg w=wg w0 /\
exists q tail,vs=ValWord q::tail /\ digits_at w q (a/d) 0 8.
Definition single_bits (w0:world) E a d q u m (l:env) (w:world) (cost:N) :=
wg w=wg w0 /\ exists j c k,j<=m /\ division_prefix a d (radix32^j) c (w2n k) /\
digits_at w q (a/d) j 8 /\ digits_at w u a 0 j /\
l=upd (strlit "j") (ValWord(n2w j)) (upd (strlit "k") (ValWord k) E) /\ cost+4100*j<=80000.
Definition short_table:specs:=[(strlit "div64by32",tracked divide_inputs 4000 divide_result)].
Lemma short_ok F:@specs_ok F short_table.
Proof. apply specs_cons;[apply divide_value|apply specs_nil]. Qed.
Theorem single_spec F a d:@spec_ok F (strlit "divmnu") (tracked (single_inputs a d) long_price (single_result a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _ (short_ok F) long_decl eq_refl).
intros vs w kx kr Sh ((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;fin Hx.
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (single_bits w l a d q u m)) end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply division_start;[exact D|apply N.div_small;exact A].
- split.
+ intros i I J. rewrite Q by lia. unfold limb.
assert (L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert (radix32^m<=radix32^i) by (apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by (pose proof (N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+ split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost (Glob&j&c&k&Le&P&T&Read&->&Pay);enter Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
+ do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact (proj1 P)|].
split;[change (w2n(digit_at w1 u (j-1))<radix32);rewrite Read by lia;apply limb_small|exact B].
+ match goal with X:divide_result _ _ _ _ |- _ =>
destruct X as (h1&l1&d1&q1&r1&Eq&Ret&W&QR);
injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w'
end.
rewrite V in QR. change (division_prefix (w2n k*radix32+w2n(digit_at w1 u (j-1))) d 1 (w2n q1) (w2n r1)) in QR.
rewrite Read in QR by lia.
assert (J:j-1+1=j) by lia.
destruct (quotient_digit a d (j-1) c (w2n k) _ _ ltac:(rewrite J;exact P) QR) as [Next Val].
lwalk;fin Hx.
split;[exact Glob|]. exists (j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
* intros i I Y. rewrite digit_stored by lia. destruct (N.eqb_spec (j-1) i);[subst i;symmetry;exact Val|apply T;lia].
* split.
-- intros i I Y. rewrite <- Read by lia. unfold digit_at,word_at,stored;cbn [wm].
destruct(decide _) as [X|X];[exfalso;exact(Sep (j-1) i ltac:(lia) ltac:(lia) X)|reflexivity].
-- split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. cbn [word_cmp] in G. rewrite lower_iff in G.
rewrite small_word in G by (unfold wrap;lia). rewrite small_word in G by (unfold wrap;lia).
apply N.ltb_ge in G. assert (j=0) by lia. subst j.
lwalk;fin Hx. apply Hr;[unfold after,long_price,round_price in *;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite <-T by lia.
unfold digit_at,word_at,stored;cbn [wm]. destruct(decide _) as [X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.
End Qz40a5.

Module Qz40a6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5 Qz40a3.
Lemma pair_shift (a:word 64) b :
(w2n a+wrap*b)/wrap=b.
Proof. rewrite N.mul_comm,N.div_add by (unfold wrap;discriminate).
rewrite N.div_small by apply below_wrap. reflexivity. Qed.
Lemma pair_drop (a:word 64) b i:
limb (w2n a+wrap*b) (2+i)=limb b i.
Proof. unfold limb. rewrite N.pow_add_r,<-N.Div0.div_div.
change (radix32^2) with wrap;rewrite pair_shift;reflexivity. Qed.
Lemma pair_low (a:word 64) b:limb (w2n a+wrap*b) 0=w2n a mod radix32.
Proof.
unfold limb;rewrite N.pow_0_r,N.div_1_r.
change wrap with (radix32*radix32);rewrite <-N.mul_assoc,(N.mul_comm radix32 (radix32*b)),N.Div0.mod_add;reflexivity.
Qed.
Lemma pair_high (a:word 64) b:limb (w2n a+wrap*b) 1=w2n a/radix32.
Proof.
unfold limb;rewrite N.pow_1_r. change wrap with (radix32*radix32).
rewrite <-N.mul_assoc,(N.mul_comm radix32 (radix32*b)),N.div_add by discriminate.
rewrite (N.mul_comm radix32 b),N.Div0.mod_add,N.mod_small by apply high_part. reflexivity.
Qed.
Definition exact_put (vs:list(panSem.v 64)) (w:world) (_:panSem.v 64) (w':world):Prop:=
forall p a b c d,vs=[ValWord p;quad_value a b c d] ->
wg w'=wg w /\ digits_at w' p (four_value a b c d) 0 8 /\
forall x,(forall i,i<8 ->cell p i<>x) ->word_at w' x=word_at w x.
Theorem exact_put_spec F:@spec_ok F (strlit "u256_to_digits") (tracked put_args 200 exact_put).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil put_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|x [|? ?]]];try discriminate Sh;try contradiction Few;clear Sh.
cbn [put_args four] in Few.
destruct x as [?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try contradiction Few;clear Few.
unfold guestFn_u256_to_digits;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|].
repeat match goal with H:ordinaryDomain _ |- _=>clear H end.
repeat match goal with H:wordLang.word_sh ast.Lsr _ _=Some _ |- _=>apply right_shift in H end.
intros p' a' b' c' d' E;unfold quad_value in E;injection E as <- <- <- <- <-;split;[reflexivity|].
match goal with |-context[digits_at ?W p]=>match W with context[stored (stored (stored (stored (stored (stored (stored (stored w p ?c0) _ ?c1) _ ?c2) _ ?c3) _ ?c4) _ ?c5) _ ?c6) _ ?c7]=>pose proof(eight_digits w p c0 c1 c2 c3 c4 c5 c6 c7) as At end end.
cbv zeta in At;destruct At as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
split.
- intros j _ Hj;assert(j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]] by lia.
all:rewrite ?A0,?A1,?A2,?A3,?A4,?A5,?A6,?A7,?low_part.
all:unfold four_value;change 18446744073709551616 with wrap.
all:try match goal with H:w2n ?x=_ |-w2n ?x=_=>rewrite H end.
all:repeat match goal with |- _=limb (w2n ?x+wrap*?y) ?i=>
let j:=eval compute in (i-2) in change (limb (w2n x+wrap*y) i) with (limb (w2n x+wrap*y) (2+j));rewrite (pair_drop x y j) end.
all:try rewrite pair_low;try rewrite pair_high;try reflexivity.
+ unfold limb;rewrite N.pow_0_r,N.div_1_r;reflexivity.
+ unfold limb;rewrite N.pow_1_r,N.mod_small by apply high_part;reflexivity.
- intros x Sep.
assert(S: p<>x /\ (p+n2w 8)%w<>x /\ (p+n2w 16)%w<>x /\ (p+n2w 24)%w<>x /\ (p+n2w 32)%w<>x /\ (p+n2w 40)%w<>x /\ (p+n2w 48)%w<>x /\ (p+n2w 56)%w<>x).
{ repeat split;[specialize(Sep 0 eq_refl)|specialize(Sep 1 eq_refl)|specialize(Sep 2 eq_refl)|specialize(Sep 3 eq_refl)|specialize(Sep 4 eq_refl)|specialize(Sep 5 eq_refl)|specialize(Sep 6 eq_refl)|specialize(Sep 7 eq_refl)];
unfold cell in Sep;rewrite word_mul_n2w in Sep;cbn [N.mul Pos.mul] in Sep;try rewrite (proj1 WORD_ADD_0) in Sep;exact Sep. }
destruct S as (S0&S1&S2&S3&S4&S5&S6&S7).
unfold word_at,stored;cbn [wm];repeat (destruct(decide _);[contradiction|]);reflexivity.
Qed.
End Qz40a6.

Module Qz40a7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5.
Definition exact_counted (vs:list (panSem.v 64)) (w:world) (v:panSem.v 64) (w':world):Prop:=match vs with
[panSem.Val (Word p);panSem.Val (Word n)]=>w'=w /\exists r,v=ValWord (n2w r) /\r<=w2n n /\(forall j,r<=j ->j<w2n n ->digit_at w p j=n2w 0) /\(0<r ->digit_at w p (r-1)<>n2w 0)|_=>False end.
Theorem exact_count_spec F:@spec_ok F (strlit "digits_len") (tracked word_pair 1000 exact_counted).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil len_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite <-(n2w_w2n n) in *;rewrite small_word in * by apply below_wrap;set(m:=w2n n) in *;clearbody m;clear n.
assert(Vm:w2n (n2w m:word 64)=m) by(apply small_word;unfold wrap;lia);cbn [exact_counted] in Hr;rewrite Vm in Hr.
apply(open_loop (count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a (i & Le & -> & -> & Zero & Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
+ apply Hr;[unfold after in *;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[exact Zero|intros _;apply word_test in H1;cbn [word_cmp] in H1;exact(nonzero_seen _ H1)]]]]].
+ exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in *;lia]]]].
intros j A B;destruct(N.eq_dec j (i-1)) as [->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_ |- _=>apply word_test_not in H1;exact(zero_seen _ H1) end.
- assert(i=0) as -> by(destruct(N.eq_dec i 0) as [|D];[assumption|exfalso;apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n (n2w 0:word 64)) with 0 in G;lia]).
walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[exact Zero|lia]]]]].
Qed.

Lemma drop_zero_limbs a m r : a<radix32^m ->r<=m ->
(forall j,r<=j ->j<m ->limb a j=0) ->a<radix32^r.
Proof.
revert r;induction m using N.peano_ind;intros r A R Z.
- assert(r=0) by lia;subst;exact A.
- destruct(N.eq_dec r (N.succ m)) as [->|D];[exact A|].
apply IHm;[|lia|intros;apply Z;lia].
specialize(Z m ltac:(lia) ltac:(lia));unfold limb in Z.
rewrite N.mod_small in Z by (apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|rewrite N.pow_succ_r',N.mul_comm in A;exact A]).
pose proof(N.div_mod a (radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
pose proof(N.mod_lt a (radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
rewrite Z,N.mul_0_r in *;lia.
Qed.
Lemma measured_length w p a m r:
a<radix32^m ->digits_at w p a 0 m ->r<=m ->
(forall j,r<=j ->j<m ->digit_at w p j=n2w 0) ->
(0<r ->digit_at w p (r-1)<>n2w 0) ->
a<radix32^r /\ (0<r ->radix32^(r-1)<=a).
Proof.
intros A D R Z T;split.
- eapply drop_zero_limbs;[exact A|exact R|]. intros j L U.
rewrite <-(D j ltac:(lia) U),Z by assumption;reflexivity.
- intro P;destruct(N.le_gt_cases (radix32^(r-1)) a) as [L|L];[exact L|].
exfalso;apply T;[exact P|]. apply word_eq_w2n;rewrite D by lia.
unfold limb;rewrite N.div_small by lia;reflexivity.
Qed.
Lemma divisor_length w p d r :
0<d -> d<2^34 ->digits_at w p d 0 8 ->r<=8 ->
(forall j,r<=j ->j<8 ->digit_at w p j=n2w 0) ->
(0<r ->digit_at w p (r-1)<>n2w 0) ->
(r=1 /\ d<radix32) \/ (r=2 /\ radix32<=d /\ 1<=limb d 1<=3).
Proof.
intros P B D R Z T.
destruct(measured_length w p d 8 r ltac:(change (d<2^256);lia) D R Z T) as [U L].
assert(0<r) by (destruct (N.eq_dec r 0) as [->|];[change(d<1) in U;lia|lia]).
specialize(L H).
assert(r<=2).
{ destruct(N.le_gt_cases r 2);[assumption|].
assert(radix32^2<=radix32^(r-1)) by (apply N.pow_le_mono_r;[discriminate|lia]).
change (2^64<=radix32^(r-1)) in H1;lia. }
destruct(N.eq_dec r 1) as [->|];[left;split;[reflexivity|exact U]|].
assert(r=2) by lia;subst r;right;split;[reflexivity|].
change (radix32<=d) in L;split;[exact L|].
unfold limb;rewrite N.pow_1_r.
assert(d/radix32<4) by (apply N.div_lt_upper_bound;[discriminate|exact B]).
rewrite N.mod_small by (unfold radix32 in *;lia).
split;[apply N.div_le_lower_bound;[discriminate|rewrite N.mul_1_r;exact L]|lia].
Qed.
End Qz40a7.

Module Qz40a8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5.
Definition area (base:word 64) (off:N):=(base+n2w off)%w.
Lemma cells_distinct base x y i j :
x+8*i<1024 -> y+8*j<1024 ->x+8*i<>y+8*j ->
cell (area base x) i<>cell (area base y) j.
Proof.
intros A B H E. unfold cell,area in E.
rewrite !word_mul_n2w,<-!WORD_ADD_ASSOC,!word_add_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n) in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Lemma store_other w p i c q j:cell p i<>cell q j ->
digit_at (stored w (cell p i) c) q j=digit_at w q j.
Proof.
unfold digit_at,word_at,stored,cell;cbn [wm]. intro D;destruct(decide _);[contradiction|reflexivity].
Qed.
Definition dividend_area base w a d:=
wg w (strlit "u256_ws")=Some(ValWord base) /\
digits_at w (area base 424) a 0 8 /\ digits_at w (area base 560) d 0 8.
Definition cleared base w a d m:=dividend_area base w a d /\ digits_at w (area base 216) 0 0 m.
Lemma clear_next base w a d i:i<16 ->cleared base w a d i ->
cleared base (stored w (cell (area base 216) i) (n2w 0)) a d (i+1).
Proof.
intros I ((G&U&V)&Q);split.
- split;[exact G|];split;intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
- intros j L B;unfold cell;rewrite digit_stored by lia.
destruct(N.eqb_spec i j);[|apply Q;lia].
unfold limb;rewrite N.Div0.div_0_l;reflexivity.
Qed.
Lemma clear_remainder base w a d i:i<8 ->cleared base w a d 16 ->
cleared base (stored w (cell (area base 352) i) (n2w 0)) a d 16.
Proof.
intros I ((G&U&V)&Q);split;[split;[exact G|split]|];intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
Qed.
Definition div_call base m n :=[ValWord(area base 216);ValWord(area base 352);
ValWord(area base 424);ValWord(n2w m);ValWord(area base 560);ValWord(n2w n)].
Definition ws_args a d n (vs:list(panSem.v 64)) w:=
exists base m,vs=div_call base m n /\ cleared base w a d 16 /\
m<=8 /\ n<=m /\ a<radix32^m /\ 0<d /\ d<2^34 /\
((n=1 /\ d<radix32) \/ (n=2 /\ radix32<=d /\ 1<=limb d 1<=3)).
Lemma ws_single a d vs w:ws_args a d 1 vs w -> single_inputs a d vs w.
Proof.
intros (base&m&->&((G&U&V)&Q)&M&L&A&D&B&[(E&S)|(E&_) ]);[|discriminate].
exists (area base 216),(area base 352),(area base 424),m,(area base 560).
split;[reflexivity|]. split;[exact M|]. split;[exact A|]. split;[exact D|]. split;[exact S|].
split.
- specialize(V 0 ltac:(lia) eq_refl);unfold digit_at,limb in V.
rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0),N.pow_0_r,N.div_1_r,N.mod_small in V by exact S;exact V.
- split;[intros j J K;apply U;lia|]. split;[intros j J K;apply Q;lia|].
split;[intros i j I J;apply cells_distinct;lia|].
intros i I;pose proof(cells_distinct base 352 216 0 i ltac:(lia) ltac:(lia) ltac:(lia)) as X.
unfold cell in X;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in X;exact X.
Qed.
Import Qz3f7b.
Definition ws_any a d (vs:list(panSem.v 64)) w:=exists n,ws_args a d n vs w.
Theorem ws_cases F a d :
@spec_ok F (strlit "divmnu") (tracked (ws_args a d 2) long_price (single_result a d)) ->
@spec_ok F (strlit "divmnu") (tracked (ws_any a d) long_price (single_result a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh ((n&X)&Hx&Hr).
assert(n=1 \/ n=2) by (destruct X as (?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as [->| ->].
- exact (single_spec F a d ps body sh Decl s w vs kx kr M W L Sh (conj (ws_single _ _ _ _ X) (conj Hx Hr))).
- exact (Two ps body sh Decl s w vs kx kr M W L Sh (conj X (conj Hx Hr))).
Qed.
End Qz40a8.

Module Qz40a9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz40a5 Qz40a3 Qz40a6 Qz40a7 Qz40a8 Qz110 Qz10f.
Definition keep_read:=tracked (fun _ _=>True) 100 (fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F (strlit "digits_to_u256") keep_read.
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil words_decl eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked put_args 200 exact_put);
(strlit "digits_len",tracked word_pair 1000 exact_counted);
(strlit "divmnu",tracked (ws_any a d) long_price (single_result a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F (strlit "divmnu") (tracked (ws_args a d 2) long_price (single_result a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F (exact_calls a d).
Proof.
intro T;apply specs_cons;[apply exact_put_spec|apply specs_cons;[apply exact_count_spec|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d (vs:list(panSem.v 64)) w:=
vs=[ValWord(area base 424);ValWord(n2w 8);word256 (n2w d)] /\
wg w (strlit "u256_ws")=Some(ValWord base) /\ digits_at w (area base 424) a 0 8 /\
a<2^256 /\ 0<d /\ d<2^34 /\ d<=a.
Definition exact_result base a d (_:list(panSem.v 64)) (w:world) (_:panSem.v 64) w':=
wg w' (strlit "u256_ws")=Some(ValWord base) /\ digits_at w' (area base 216) (a/d) 0 8.
Definition clear_state E base a d n target (l:env) (w:world) (k:N):Prop:=
exists i,i<=n /\ l=upd (strlit "i") (ValWord (n2w i)) E /\ k+60*(n-i)<=target /\
cleared base w a d (if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F (strlit "digits_divmod") (tracked (exact_args base a d) divmod_price (exact_result base a d)).
Proof.
intro T;apply(body_ok F (exact_calls a d) 40 _ _ _ _ _ (exact_calls_ok F a d T) divmod_decl eq_refl).
intros vs w kx kr Sh ((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn [function_body body].
lwalk;fin2 Hx.
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as <-;injection H0 as <-;injection H1 as <-.
destruct(H3 (area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0) eq_refl) as (GG&VV&Frame).
assert(E:four_value (n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold four_value;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:digits_at w' (area base 424) a 0 8).
{ intros j L U. unfold digit_at. rewrite Frame;[apply Read;lia|intros i I;apply cells_distinct;lia]. }
match goal with X:exact_counted _ w' _ ?u,Y:exact_counted _ ?u _ _ |- _=>
destruct Y as (->&m&Em&M&Zm&Tm);destruct X as (->&n&En&N&Zn&Tn);injection Em as ->;injection En as -> end.
change (w2n(n2w 8:word 64)) with 8 in *.
destruct(measured_length _ _ a 8 m A UU M Zm Tm) as (Ma&_).
destruct(measured_length _ _ d 8 n ltac:(change(d<2^256);lia) VV N Zn Tn) as (_&Nd).
pose proof(divisor_length _ _ d n D B VV N Zn Tn) as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1)) by (apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (clear_state l base a d 16 5000)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0) in U;lia]. }
intros l u e (i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply clear_next;assumption]]]. }
apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16) by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0 |- _=>apply more_up in L;unfold wrap;lia end. }
match goal with |- goes _ _ (While _ _) ?l _ ?x _ _ _ _=>apply(open_loop (clear_state l base a d 8 8000)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|apply clear_remainder;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,divmod_price,long_price,round_price in *;lia|].
subst w'1.
match goal with Y:single_result _ _ _ _ _ _ |- _=>destruct Y as (Keep&q&tail&Eq&Ans);injection Eq as <- _ end.
split;[rewrite Keep;exact (proj1 (proj1 Cl'))|exact Ans].
Qed.
End Qz40a9.

Module Qz40aa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz40a3 Qz110 Qz10f.
Definition lt_args a b c d x (vs:list(panSem.v 64)) (_:world) :=
vs=[quad_value a b c d;word256 x].
Definition lt_post a b c d (x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64) w' :=
w'=w /\ ((v=ValWord(n2w 1) /\ four_value a b c d<w2n x) \/
(v=ValWord(n2w 0) /\ w2n x<=four_value a b c d)).
Lemma higher_limb a b c d (x:word 64):
(b<>n2w 0 \/ c<>n2w 0 \/ d<>n2w 0) ->w2n x<=four_value a b c d.
Proof.
intros H. pose proof (below_wrap x) as L. unfold wrap in L.
assert (P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec (w2n z) 0) as [E|];[exfalso;apply Z;rewrite <- (n2w_w2n z),E;reflexivity|lia]. }
unfold four_value;destruct H as [N|[N|N]];apply P in N;lia.
Qed.
Lemma lt_value F a b c d x:@spec_ok F (strlit "u256_lt")
(tracked (lt_args a b c d x) 100 (lt_post a b c d x)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil lt_decl eq_refl).
intros vs w kx kr Sh (->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,quad_value,word256,zw;cbn [function_body body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with
| E:(if word_cmp NotEqual ?t _ then _ else _)<>_ |- _=>apply word_test in E;apply nonzero_seen in E
| E:(if word_cmp NotEqual ?t _ then _ else _)=_ |- _=>apply word_test_not in E;apply zero_seen in E;subst t
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply word_test in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply word_test_not in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_ge in E
end.
all:try solve[match goal with E:w2n ?y<w2n _ |- _=>change (w2n y<0) in E;lia end].
all:try solve[right;split;[reflexivity|apply higher_limb;auto]].
all:change (four_value a (n2w 0) (n2w 0) (n2w 0)) with (w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End Qz40aa.

Module Qz40ab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz40a5 Qz40a3 Qz11b.
Lemma joined_digit (x y:word 64): w2n x<radix32 -> w2n y<radix32 ->
w2n (word_or x (word_or (word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite <- (n2w_w2n y) at 1;rewrite word_lsl_n2w. change (dimindex 64-1) with 63.
cbn [N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change (w2n(n2w 0:word 64)) with 0.
rewrite N.lor_0_r,n2w_w2n. change (2^32) with radix32.
rewrite (small_word (w2n y*radix32)) by(unfold wrap,radix32 in *;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in *;lia).
reflexivity.
Qed.
Lemma limb_decompose a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma eight_value a: a<2^256 ->
a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+
wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof (limb_decompose a 0) as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7 (cbn [N.add Pos.add Pos.succ Pos.add_carry] in E;rewrite (limb_decompose a _) in E).
cbn [N.add Pos.add Pos.succ Pos.add_carry] in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in *;lia.
Qed.
Definition read_args a (vs:list(panSem.v 64)) w :=exists p,vs=[ValWord p] /\ digits_at w p a 0 8 /\ a<2^256.
Definition read_result a (_:list(panSem.v 64)) (w:world) (v:panSem.v 64) w' :=
w'=w /\ exists b c d e,v=quad_value b c d e /\ four_value b c d e=a.
Lemma join_at a w p i:digits_at w p a 0 8 ->i+1<8 ->
w2n (word_or (digit_at w p i) (word_or (word_lsl (digit_at w p (i+1)) 32) (n2w 0)))=
limb a i+limb a (i+1)*radix32.
Proof.
intros D U. rewrite joined_digit;rewrite !D by lia;try apply limb_small;reflexivity.
Qed.
Lemma read_spec F a:@spec_ok F (strlit "digits_to_u256") (tracked (read_args a) 100 (read_result a)).
Proof.
apply(body_ok F [] 30 _ _ _ _ _ specs_nil words_decl eq_refl).
intros vs w kx kr Sh ((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y |- _=>apply left_shift in H;[subst y|reflexivity] end.
pose proof(join_at a w p 0 D eq_refl) as L0.
pose proof(join_at a w p 2 D eq_refl) as L2.
pose proof(join_at a w p 4 D eq_refl) as L4.
pose proof(join_at a w p 6 D eq_refl) as L6.
unfold digit_at in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn [N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul] in L0,L2,L4,L6.
rewrite (proj1 WORD_ADD_0) in L0.
change (w2n(n2w 32:word 64)) with 32.
unfold four_value;rewrite L0,L2,L4,L6;symmetry;exact(eight_value a B).
Qed.
End Qz40ab.

Module Qz40ac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz409e Qz11b.

Lemma joined_value (lo r u v:word 64) i :
i<64 -> w2n r<2^63 ->
wordLang.word_sh ast.Lsl r (w2n (n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo (w2n (n2w i:word 64))=Some v ->
w2n (word_or u (word_or (word_and v (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change (Some (word_lsl r 1)=Some u) in S. injection S as <-.
rewrite small_word in T by (unfold wrap;lia). unfold wordLang.word_sh in T.
replace (dimindex 64<=?i) with false in T by (symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change (Some (word_lsr lo i)=Some v) in T. injection T as <-.
replace (word_and (n2w 1) (word_1comp (n2w 0:word 64))) with (n2w 1:word 64) by (vm_compute;reflexivity).
assert (A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(below_wrap lo)].
assert (2^i<>0) by (apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt (w2n lo/2^i) 2 ltac:(lia)) as B.
rewrite <- (n2w_w2n r) at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change (w2n(n2w 0:word 64)) with 0.
change (w2n(n2w 1:word 64)) with (N.ones 1).
change (dimindex 64-1<?1) with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change (2^1) with 2. repeat (rewrite (small_word (w2n lo / 2^i mod 2)) by (unfold wrap in *;lia)). rewrite (small_word (w2n r * 2)) by (unfold wrap in *;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in *;lia). lia.
Qed.
Lemma q_push i q t :
0<i -> i<=64 -> q*2^i<2^64 ->
wordLang.word_sh ast.Lsl (n2w 1:word 64) (w2n (n2w(i-1):word 64))=Some t ->
word_or (n2w(q*2^i)) (word_or t (n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by (unfold wrap;lia).
apply left_shift in S;[subst t|lia]. rewrite word_lsl_n2w.
change (dimindex 64-1) with 63. destruct (N.ltb_spec 63 (i-1));[lia|].
assert (A:2^(i-1)<2^i) by (apply N.pow_lt_mono_r;lia).
assert (B:2^i<=2^64) by (apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change (w2n(n2w 0:word 64)) with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in *;lia).
rewrite n2w_w2n,small_word by(unfold wrap in *;lia). rewrite N.lor_comm. rewrite (pack_lanes _ q _ A).
replace (q*2^i) with (q*(2*2^(i-1))) by (rewrite <-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity).
f_equal;ring.
Qed.

Definition small_inputs (vs:list (panSem.v 64)) (_:world) :=
exists x d, vs=[ValWord x;ValWord d] /\ 0<w2n d /\ w2n d<=2^63.
Definition small_result (vs:list (panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists x d q r, vs=[ValWord x;ValWord d] /\ v=panSem.RStruct [ValWord q;ValWord r] /\
w'=w /\ division_prefix (w2n x) (w2n d) 1 (w2n q) (w2n r).
Definition small_bits (x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=64 /\ division_prefix (w2n x) (w2n d) (2^i) q (w2n r) /\ q*2^i<2^64 /\
l=[(strlit "i",ValWord (n2w i));(strlit "r",ValWord r);(strlit "q",ValWord (n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w /\ a+100*i<=6500.
Theorem small_value F:@spec_ok F (strlit "udivmod") (tracked small_inputs 7000 small_result).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil Qz3f7c.small_decl eq_refl).
intros vs w kx kr Sh ((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in *;lia).
{ apply word_test in H0. cbn [word_cmp] in H0. apply bool_decide_spec in H0. subst d. change (0<0) in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _ => apply word_test in X;cbn [word_cmp] in X;rewrite lower_iff in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply division_start;[assumption|apply N.div_1_r]. }
apply(open_loop (small_bits lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply division_start;[exact H|]. apply N.div_small. exact (below_wrap lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a (i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(Pos:0<i) by(destruct(N.eq_dec i 0) as [->|];[exfalso;apply G;reflexivity|lia]).
rewrite down_word by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
all: match goal with X:context[word_cmp NotLower _ _] |- _ => rename X into Cond end.
all: assert (I:i-1<64) by lia;
pose proof (joined_value lo r w0 w1 (i-1) I ltac:(pose proof(proj1 P);lia) Sh Sh0) as J;
remember (word_or w0 (word_or (word_and w1 (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0))) as t;
assert (Pow:2^i=2^(i-1)*2) by
(rewrite N.mul_comm,<-N.pow_succ_r';replace (N.succ (i-1)) with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof (division_bit _ _ _ _ _ _ (N.pow_nonzero 2 (i-1) ltac:(lia)) P' (eq_refl : (w2n lo/2^(i-1)) mod 2=(w2n lo/2^(i-1)) mod 2)) as V;
cbv zeta in V;rewrite <- J in V.
+ apply word_test in Cond. cbn [word_cmp] in Cond. rewrite lower_iff in Cond.
apply Bool.negb_true_iff,N.ltb_ge in Cond.
rewrite (proj2 (N.leb_le _ _) Cond) in V.
rewrite (q_push i q w2 Pos Le Low Sh1).
exists (i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
* assert (U:q<2^(64-i)).
{ apply N.mul_lt_mono_pos_r with (p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite <-N.pow_add_r. replace (64-i+i) with 64 by lia. exact Low. }
assert (W:2^64=2^(64-i)*2^i) by (rewrite <-N.pow_add_r;f_equal;lia).
pose proof (N.mul_le_mono_r _ _ (2^i) (ltac:(lia):q+1<=2^(64-i))). nia.
* split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
+ apply word_test_not in Cond. cbn [word_cmp] in Cond. rewrite lower_iff in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite (proj2 (N.leb_gt _ _) Cond) in V.
exists (i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace (2*q*2^(i-1)) with (q*2^i) by (rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in *;lia].
- apply word_test_not in G. rewrite Qz4061.small_less in G by lia.
apply N.ltb_ge in G. assert (i=0) by lia. subst i.
split;[apply Hx;unfold after in *;lia|]. apply Hr;[unfold after in *;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in *;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End Qz40ac.

Module Qz40ad.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7b Qz3f7a Qz110 Qz112 Qz10f Qz40a3.
Lemma or_pair_zero (a b:word 64):word_or a b=n2w 0 <-> a=n2w 0 /\ b=n2w 0.
Proof.
split;[|intros [-> ->];reflexivity].
intro E;apply (f_equal w2n) in E;unfold word_or in E;change (w2n(n2w 0:word 64)) with 0 in E.
rewrite small_word in E by (apply (or_fits _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as [A B];split;[rewrite <- (n2w_w2n a),A|rewrite <- (n2w_w2n b),B];reflexivity.
Qed.
Lemma or_quad_zero (a b c d:word 64):
word_or a (word_or b (word_or c (word_or d (n2w 0))))=n2w 0 <-> four_value a b c d=0.
Proof.
rewrite !or_pair_zero. unfold four_value.
split;[intros (->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change (w2n(n2w 0:word 64)) with 0;lia.
Qed.
Definition from_post (vs:list(panSem.v 64)) (_:world) v (_:world) := forall x,vs=[ValWord x] ->v=word256 x.
Definition from_op :=tracked (fun _ _=>True) 100 from_post.
Lemma from_spec F:@spec_ok F (strlit "u256_from_word") from_op.
Proof.
apply(body_ok F [] 5 _ _ _ _ _ specs_nil from_lookup eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after;lia|intros y E;injection E as <-;reflexivity].
Qed.
Definition zero_post (vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) := forall a b c d,vs=[quad_value a b c d] ->
exists z,v=ValWord z /\ (z=n2w 0 <-> four_value a b c d<>0).
Definition zero_op:=tracked (fun _ _=>True) 100 zero_post.
Lemma zero_spec F:@spec_ok F (strlit "u256_is_zero") zero_op.
Proof.
apply(body_ok F [] 5 _ _ _ _ _ specs_nil iszero_lookup eq_refl).
intros vs w kx kr Sh (_&Hx&Hr).
destruct vs as [|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in *;lia).
assert(O:wordLang.word_op Or [a;b;c;d]=Some (word_or a (word_or b (word_or c (word_or d (n2w 0)))))) by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in *;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold quad_value in E;injection E as <- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite <-or_quad_zero;cbn [word_cmp] in H.
all:destruct (bool_decide _) eqn:Z;[apply bool_decide_spec in Z|assert (NZ:word_or a (word_or b (word_or c (word_or d (n2w 0))))<>n2w 0) by (intro Y; match type of Z with ?b=false => assert(b=true) by (apply bool_decide_spec;exact Y) end; congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0) by (intro Y;apply (f_equal w2n) in Y;discriminate);intuition congruence.
Qed.
End Qz40ad.

Module Qz40ae.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz40a5 Qz40a3 Qz40a6 Qz40ab Qz40a8 Qz40a9 Qz40aa Qz40ac Qz409e Qz110 Qz10f Qz40ad.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked (exact_args base a d) divmod_price (exact_result base a d) vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked (lt_args a b c d x) 100 (lt_post a b c d x));
(strlit "udivmod",tracked small_inputs 7000 small_result);
(strlit "u256_to_digits",tracked put_args 200 exact_put);
(strlit "digits_divmod",flex_digits (four_value a b c d) (w2n x));
(strlit "digits_to_u256",tracked (read_args (four_value a b c d/w2n x)) 100 (read_result (four_value a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F (four_value a b c d) (w2n x) ->
@specs_ok F (both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply lt_value|apply specs_cons;[apply small_value|apply specs_cons;[apply exact_put_spec|apply specs_cons;[|apply specs_cons;[apply read_spec|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh (base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n (_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=
exists a b c d r s t u, v=panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ four_value a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal (n2w _) (n2w 1) then _ else _)=_ |- _=>discriminate H | H:(if word_cmp Equal (n2w 0) (n2w 1) then _ else _)<>_ |- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with |- _ /\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F (four_value a b c d) (w2n x) ->
@spec_ok F (strlit "u256_divmod") (tracked (lt_args a b c d x) word_price (result_pair (four_value a b c d/w2n x))).
Proof.
intros P B T;apply (body_ok F (both_calls a b c d x) 40 _ _ _ _ _ (both_calls_ok F a b c d x T) both_decl eq_refl).
intros vs w kx kr Sh (E&Hx&Hr);unfold lt_args in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,quad_value,word256,zw;cbn [function_body body];together;fin3 Hx.
{ apply word_test in H;cbn [word_cmp] in H;apply bool_decide_spec in H.
apply or_pair_zero in H as [X _];subst x;change (0<0) in P;lia. }
{ reflexivity. }
match goal with Y:lt_post _ _ _ _ _ _ _ _ _ |- _=>destruct Y as (->&[(->&L)|(->&L)]) end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,word_price,divmod_price,long_price,round_price in *;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+ exists a,x;split;[reflexivity|split;[exact P|lia]].
+ match goal with Y:small_result _ _ _ _ |- _=>destruct Y as (aa&xx&q&r&Eq&->&_&QR);injection Eq as <- <- end.
match goal with E:(if word_cmp Equal (word_or _ _) _ then _ else _)<>_ |- _=>
apply word_test in E;cbn [word_cmp] in E;apply bool_decide_spec in E;
rewrite !or_pair_zero in E;destruct E as (->&->&->&_) end.
together;apply Hr;[unfold after,word_price,divmod_price,long_price,round_price in *;lia|].
do 8 eexists;split;[reflexivity|].
change (w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(division_read _ _ _ _ QR)).
+ destruct v as [[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6 (area base 424) a b c d eq_refl) as (GG&DD&_).
assert(Lim:four_value a b c d<2^256).
{ clear;pose proof(below_wrap a);pose proof(below_wrap b);pose proof(below_wrap c);pose proof(below_wrap d);unfold four_value,wrap in *;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C (GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z |- _=>is_var z;rewrite GU in Y;injection Y as <- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists (area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize (four_value a b c d);intros y;nia. }
destruct H9 as (_&e&f&g&h&->&Ans).
destruct (quad_words r (eq_sym H7)) as (r1&r2&r3&r4&->).
unfold quad_value;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,word_price,divmod_price,long_price,round_price in *;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End Qz40ae.

Module Qz40af.
Import NArith Lia.
Local Open Scope N_scope.

(* One invariant for both Pancake and Word. When the ratio is large a
   returning iteration doubles the accumulator. Otherwise it halves the
   accumulator after the first 1027 iterations. *)
Definition taylor_window (n d i a:N) :=
1 <= i /\ i <= 1284 /\ a < 2^256 /\
(a = 0 \/ (0 < d /\
((514*d <= n /\ i <= 256 /\ 2^(i-1) <= a) \/
(n < 514*d /\ a*2^(i-1028) < 2^256)))).

Lemma taylor_initial n d a :
a < 2^256 -> (d=0 -> a=0) -> taylor_window n d 1 a.
Proof.
intros A Z. unfold taylor_window. split;[lia|]. split;[lia|]. split;[exact A|].
destruct (N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct (N.le_gt_cases (514*d) n).
- left. change (514*d<=n /\ 1<=256 /\ 1<=a). lia.
- right. change (n<514*d /\ a*1<2^256). lia.
Qed.

Lemma taylor_active n d i a :
taylor_window n d i a -> a<>0 -> i<=1283 /\ 0<d.
Proof.
intros (_&I&_&[Z|[D [[_ [J _]]|[_ A]]]]) H; try lia.
assert (i<>1284);[intro E;subst i;change (a * 2^256 < 2^256) in A;lia|lia].
Qed.

Lemma taylor_advance n d i a b :
taylor_window n d i a -> a<>0 -> b<2^256 ->
b = (a*n)/(i*d) -> taylor_window n d (i+1) b.
Proof.
intros W H B E. destruct (taylor_active _ _ _ _ W H) as [I D].
destruct W as (Lo&_&_&[Z|[_ [[L [J G]]|[L G]]]]);[contradiction| |].
- assert (Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert (T:2*(i*d)<=n) by nia. pose proof (N.mul_le_mono_l _ _ a T). nia. }
assert (P:2^((i+1)-1)<=b).
{ replace (i+1-1) with (N.succ (i-1)) by lia.
rewrite N.pow_succ_r';lia. }
assert (i<>256).
{ intro T;subst i. change (2^256<=b) in P. lia. }
unfold taylor_window. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold taylor_window. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. right. split;[exact L|].
destruct (N.le_gt_cases 1028 i) as [J|J].
+ assert (Q:(i*d)*b<=a*n) by (rewrite E;apply N.Div0.mul_div_le).
assert (T:2*n<i*d) by nia.
assert (R:2*b<=a).
{ destruct (N.eq_dec b 0);[lia|].
pose proof (proj1 (N.mul_lt_mono_pos_l b _ _ ltac:(lia)) T). nia. }
replace (i+1-1028) with (N.succ (i-1028)) by lia.
rewrite N.pow_succ_r'. nia.
+ replace (i+1-1028) with 0 by lia. rewrite N.pow_0_r,N.mul_1_r. exact B.
Qed.
End Qz40af.

Module Qz40b0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz3f8f Qz110 Qz112 Qz10f Qz40a3 Qz40a2 Qz40af.
Definition fixed_cost (f:mlstring) := match attempt_fixed_prices f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh (G:list (panSem.v 64)->Prop) (P:list (panSem.v 64)->panSem.v 64->Prop) :
decl_of f ps body sh -> attempt_fixed_prices f=Some(fixed_cost f) ->
(forall (s t:state 64 F) vs v, code s=guest_table ->
locals s=FEMPTY |++ ZIP (map fst ps,vs) ->
List.map snd ps=List.map (shape_of (a:=64)) vs -> G vs ->
evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->
@spec_ok F f (tracked (fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh (A & Hx & Hr) r t k E Nt K.
unfold decl_of in D;rewrite D in D';injection D' as <- <- <-.
pose proof(@attempt_fixed_sound F _ _ _ _ _ D C s r t k M E Nt K) as Le.
destruct r as [[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP (globals t)|};split;[apply world_exists|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition fast_in (vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition fast_out (vs:list(panSem.v 64)) v :=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition full_in (vs:list(panSem.v 64)) :=exists a b c d w,vs=[quad_value a b c d;word256 w].
Definition full_out (vs:list(panSem.v 64)) v :=forall a b c d w,vs=[quad_value a b c d;word256 w] ->
product_out v (four_value a b c d*w2n w).
Definition op_spec f G P:=tracked (fun vs _=>G vs) (fixed_cost f) (fun vs _ v _=>P vs v).
Local Transparent guest_table guestAst.
Lemma full_decl:decl_of (strlit "u256_mul_full") binary_args (function_body guestFn_u256_mul_full) (Comb [One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:fixed_cost (strlit "u256_mul")<=100000 /\ fixed_cost (strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque guest_table guestAst.
Lemma fast_spec F:@spec_ok F (strlit "u256_mul") (op_spec (strlit "u256_mul") fast_in fast_out).
Proof.
refine(priced_return F _ _ _ _ _ _ product_lookup _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ (a&b&->&B) E x y Eq. unfold word256 in Eq. injection Eq as <- <-.
eapply small_product;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma full_spec F:@spec_ok F (strlit "u256_mul_full") (op_spec (strlit "u256_mul_full") full_in full_out).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply full_return;[exact C| | |exact E];rewrite L;reflexivity.
Qed.
End Qz40b0.

Module Qz40b1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz3f8f Qz110 Qz112 Qz10f Qz40a3 Qz40a2 Qz40af Qz40b0 Qz40ad Qz95.
Definition small_quotient (vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=
forall a b c d x, vs=[quad_value a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->
exists e f g h,v=quad_value e f g h /\ four_value e f g h=four_value a b c d/w2n x.
Definition div_op:=tracked (fun _ _=>True) quotient_work_price small_quotient.
Definition trap_op:=op_spec (strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",from_op);
(strlit "u256_is_zero",zero_op);
(strlit "u256_mul",op_spec (strlit "u256_mul") fast_in fast_out);
(strlit "u256_mul_full",op_spec (strlit "u256_mul_full") full_in full_out);
(strlit "u256_div",div_op);
(strlit "u256_add",cost_only 100000);
(strlit "trap_with",trap_op)].
Local Transparent guest_table guestAst.
Lemma add_decl:decl_of (strlit "u256_add") binary_args (function_body guestFn_u256_add) (Comb [One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Lemma taylor_ops_ok F:@spec_ok F (strlit "u256_div") div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply zero_spec|].
apply specs_cons;[apply fast_spec|].
apply specs_cons;[apply full_spec|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply (fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ trap_lookup _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(trap_excludes_return _ _ _ E).
Qed.
Example trap_price:fixed_cost (strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End Qz40b1.

Module Qz40b2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz3f8f Qz110 Qz112 Qz10f Qz40a3 Qz40a2 Qz40af Qz40b0 Qz40ad Qz40b1.
Definition blob_inputs (vs:list(panSem.v 64)) (_:world) :=exists n, vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000 (fun _ _ _ _=>True).
Local Transparent guest_table guestAst.
Lemma exp_decl:decl_of (strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (function_body guestFn_taylor_exponential) (Comb [One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Local Opaque fixed_cost quotient_work_price.
Ltac pay_series := unfold after in *;try rewrite quotient_work_value in *;
repeat match goal with H: ?X |- _ => lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den := (n2w 11684671:word 64).
Lemma quad_limit a b c d:four_value a b c d<2^256.
Proof.
pose proof(below_wrap a);pose proof(below_wrap b);pose proof(below_wrap c);pose proof(below_wrap d).
unfold four_value,wrap in *;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671 /\ i*11684671<2^34 /\ w2n (n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den) with 11684671;lia.
Qed.
Definition series (n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord (n2w i));(strlit "out",out);
(strlit "acc",quad_value a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0 <-> four_value a b c d<>0) /\
taylor_window (w2n n) 11684671 i (four_value a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
Ltac from_eq:=match goal with H:from_post [Val (Word ?x)] _ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with |- _ /\ _=>split end].
Lemma blob_spec F:@spec_ok F (strlit "u256_div") div_op ->@spec_ok F (strlit "taylor_exponential") blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _ (taylor_ops_ok F D) exp_decl eq_refl).
intros vs w kx kr Sh ((n&->)&Hx&Hr);destruct n as [[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as [MC FC].
unfold guestFn_taylor_exponential,taylor_ops,from_op,zero_op,op_spec,trap_op,div_op,op_spec;open_step;twalk;try(apply Hx;pay_series).
{ exists (n2w 1),den;split;reflexivity. }
match goal with H:fast_out _ ?v |- _=>specialize(H (n2w 1) den eq_refl);subst v end.
match goal with H:zero_post _ _ ?v _ |- _=>destruct (H den (n2w 0) (n2w 0) (n2w 0) eq_refl) as (z&->&Nz) end.
apply(open_loop (series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply taylor_initial;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k (i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W) as Lo. pose proof(proj1(proj2 W)) as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;rewrite ?quotient_work_value in *;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:four_value a b c d<>0).
{ apply Nz;cbn [word_cmp] in G;destruct(bool_decide _) eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(taylor_active _ _ _ _ W A)) as Step.
match goal with H:full_out _ ?p |- _=>destruct (H a b c d n eq_refl) as (aa&bb&cc&dd&ee&ff&gg&hh&->&P) end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or [ee;ff;gg;hh]=Some (word_or ee (word_or ff (word_or gg (word_or hh (n2w 0)))))) by reflexivity.
change (wordLang.word_op Or [ee;ff;gg;hh]) with (Some (word_or ee (word_or ff (word_or gg (word_or hh (n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists (n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step) as (_&L&V). rewrite V. clear -L. exact (N.lt_trans _ (2^34) (2^64) L eq_refl). }
assert(High:four_value ee ff gg hh=0).
{ apply or_quad_zero. cbn [word_cmp] in H4. destruct(bool_decide _) eqn:E.
- apply bool_decide_spec in E;exact E.
- apply (f_equal w2n) in H4;discriminate. }
destruct(limb_factor i Lo Step) as (Pos&Lim&V).
match goal with H:fast_out _ ?x |- _=>specialize(H (n2w i) den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w (i*11684671):word 64)=i*11684671) by(clear -Lim;apply small_word;unfold wrap;lia).
match goal with H:small_quotient _ _ ?q _ |- _=>
destruct(H aa bb cc dd (n2w(i*11684671)) eq_refl ltac:(rewrite Di;exact Pos) ltac:(rewrite Di;exact Lim)) as (j&l&m&o&->&Q) end.
match goal with H:zero_post _ _ ?x _ |- _=>destruct(H j l m o eq_refl) as (nz&->&Z) end.
exists (i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply taylor_advance;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_ |- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in *;rewrite quotient_work_value in *;lia.
Qed.
Theorem blob_price F:@spec_ok F (strlit "u256_div") div_op ->
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 6000000000000100.
Proof.
intros D.
refine(goes_budget F [(strlit "taylor_exponential",blob_op)] 10 _ [strlit "excess_blob_gas"] _ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as [|x [|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn [function_body body];twalk;unfold after in *;try lia.
exists x;reflexivity.
Qed.
End Qz40b2.

Module Qz40b3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz3f7c Qz40a3 Qz40a9 Qz40aa Qz40ae Qz110 Qz112 Qz10f Qz40b1 Qz40b2.
Definition needed_two F:=forall a d, a<2^256 -> 0<d -> d<2^34 -> two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F (strlit "u256_div") (tracked (lt_args a b c d x) quotient_work_price small_quotient).
Proof.
intros P B Two.
apply(body_ok F [(strlit "u256_divmod",tracked (lt_args a b c d x) word_price
(result_pair (four_value a b c d/w2n x)))] 20 _ _ _ _ _
(specs_cons _ _ _ (both_value F a b c d x P B (Two _ _ (quad_limit a b c d) P B)) specs_nil) quotient_lookup eq_refl).
intros vs w kx kr Sh (E&Hx&Hr);unfold lt_args in E;subst vs;clear Sh.
unfold guestFn_u256_div,binary_args;cbn [function_body body];together;try(apply Hx;unfold after,quotient_work_price in *;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _ |- _=>destruct Y as (aa&bb&cc&dd&r&s&t&u&->&A) end.
cbv beta iota;together;try(apply Hx;unfold after,quotient_work_price in *;lia).
apply Hr;[unfold after,quotient_work_price in *;lia|].
intros i j k' l y Y _ _;unfold quad_value,word256 in Y;injection Y as <- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F (strlit "u256_div") div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh (_&Hx&Hr).
destruct(classical_dec (exists a b c d x,vs=[quad_value a b c d;word256 x] /\ 0<w2n x /\ w2n x<2^34))
as [(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh (conj E (conj Hx Hr))).
- apply (cost_only_ok F _ _ _ _ _ quotient_lookup (quotient_work F) ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F ->
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End Qz40b3.

Module Qz40b4.
Import Base Classical.
Import Qz40a5 Qz11b.
Open Scope N_scope.

Lemma scaled_div a b s : s<>0 -> b<>0 -> a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.

Lemma limb_normal a i s :
s<=32 -> limb (a*2^s) (i+1) =
(limb a (i+1)*2^s+limb a i/2^(32-s)) mod radix32.
Proof.
intros S.
assert (B:radix32=2^(32-s)*2^s).
{ rewrite <-N.pow_add_r. replace (32-s+s) with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace (a*2^s/(radix32^i*radix32)) with (a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply scaled_div;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
rewrite <-N.Div0.div_div.
set (x:=a/radix32^i).
replace (x/2^(32-s)) with (x mod radix32/2^(32-s)+x/radix32*2^s).
2:{ pose proof (N.div_mod x radix32 ltac:(discriminate)) as E.
rewrite B in E at 1.
replace (2^(32-s)*2^s*(x/radix32)+x mod radix32)
with (x mod radix32+x/radix32*2^s*2^(32-s)) in E by ring.
rewrite E at 3. rewrite N.div_add by (apply N.pow_nonzero;lia). reflexivity. }
rewrite N.add_comm. rewrite <-N.Div0.add_mod_idemp_l.
rewrite <- (N.Div0.add_mod_idemp_l (x/radix32 mod radix32*2^s)). rewrite N.Div0.mul_mod_idemp_l. reflexivity.
Qed.
Lemma limb_normal_low a s :
limb (a*2^s) 0=(limb a 0*2^s) mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.

Lemma normalize_pair a i s : s<=32 ->
N.land (N.lor (limb a (i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) = limb (a*2^s) (i+1).
Proof.
intros S. rewrite limb_normal by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite <-N.pow_add_r. replace (32-s+s) with 32 by lia. apply limb_small.
Qed.
End Qz40b4.

Module Qz40b5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b.
(* In a nonzero Taylor step the high digit is one of 1, 2 and 3. *)


Definition shift_case (n s:N) : Prop := n<4 /\ 2^31<=n*2^s /\ n*2^s<2^32.
Theorem shift_value F (n:N) (L:0<n) (U:n<=3) :
@spec_ok F (strlit "nlz32") (tracked (fun vs _=>vs=[ValWord(n2w n)]) 200
(fun _ w v w'=>w'=w /\ exists s,v=ValWord(n2w s) /\ shift_case n s /\ 30<=s /\ s<=31)).
Proof.
apply(body_ok F [] 40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh (->&Hx&Hr). clear Sh.
assert (n=1 \/ n=2 \/ n=3) by lia.
destruct H as [-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all: repeat first [solve [apply Hx;unfold after in *;lia] |
solve [match goal with X: _ <> n2w 0 |- _ => exfalso;apply X;vm_compute;reflexivity end] |
solve [match goal with X: _ = n2w 0 |- _ => vm_compute in X;discriminate X end] |
progress intros | progress values |
match goal with |- match wordLang.word_sh ?o ?a ?k with _=>_ end =>
let s:=eval vm_compute in (wordLang.word_sh o a k) in
change (wordLang.word_sh o a k) with s;cbv iota end |
open_step | match goal with |- _ /\ _=>split end].
all: apply Hr;[unfold after;lia|split;[reflexivity|]].
all: first [exists 31;split;[vm_compute;reflexivity|unfold shift_case;repeat split;vm_compute;congruence] |
exists 30;split;[vm_compute;reflexivity|unfold shift_case;repeat split;vm_compute;congruence]].
Qed.
End Qz40b5.

Module Qz40b6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5 Qz40b4.
Definition masked (x:word 64):=word_and x (word_and (n2w 4294967295) (word_1comp(n2w 0))).
Lemma shift_left_digit (x:word 64) s:w2n x<radix32 ->s<=32 ->
w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite <- (n2w_w2n x) at 1;rewrite word_lsl_n2w.
change (dimindex 64-1) with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32) by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in *;nia.
Qed.
Lemma shift_right_digit (x:word 64) s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(below_wrap x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma normalized_word a i s (x y:word 64):
w2n x=limb a (i+1) ->w2n y=limb a i ->s<=32 ->
w2n(masked (word_or (word_lsl x s) (word_or (word_lsr y (32-s)) (n2w 0))))=limb (a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite low_part,<-normalize_pair by exact S.
unfold word_or;change(w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(or_fits _ _ 64 eq_refl);[exact(below_wrap _)|exact(below_wrap _)]).
rewrite shift_left_digit,shift_right_digit,X,Y,N.land_ones;[reflexivity|rewrite X;apply limb_small|exact S].
Qed.
Lemma normalized_low a s (x:word 64):
w2n x=limb a 0 ->s<=32 ->w2n(masked (word_lsl x s))=limb (a*2^s) 0.
Proof.
intros X S;unfold masked;rewrite low_part,limb_normal_low,shift_left_digit,X;
[reflexivity|rewrite X;apply limb_small|exact S].
Qed.
Lemma normalized_top a m s (x:word 64):
0<m ->a<radix32^m ->w2n x=limb a (m-1) ->s<=32 ->
w2n(word_lsr x (32-s))=limb (a*2^s) m.
Proof.
intros M A X S.
assert(Z:limb a m=0) by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(limb_normal a (m-1) s S) as E. replace (m-1+1) with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,shift_right_digit,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(limb_small a (m-1));pose proof(N.pow_nonzero 2 (32-s) ltac:(discriminate));nia.
Qed.
Import Qz40b5.
Lemma normalized_divisor d s: d<2^34 -> shift_case (limb d 1) s ->s<=31 ->
d*2^s<radix32^2 /\ 2^31<=limb (d*2^s) 1.
Proof.
intros B (_&L&U) S.
assert(H:limb d 1=d/radix32).
{ unfold limb;rewrite N.pow_1_r,N.mod_small;[reflexivity|apply N.div_lt_upper_bound;[discriminate|unfold radix32;lia]]. }
assert(R:d mod radix32<radix32) by(apply N.mod_lt;discriminate).
assert(E:d=radix32*limb d 1+d mod radix32) by(rewrite H;apply N.div_mod;discriminate).
assert(A:d*2^s<radix32^2).
{ destruct(N.eq_dec s 31) as [->|Ne].
- change (2^31) with 2147483648 in *;unfold radix32 in *;lia.
- assert(K:2^s<=2^30) by(apply N.pow_le_mono_r;lia).
apply N.le_lt_trans with (m:=d*2^30);[apply N.mul_le_mono_l;exact K|unfold radix32;lia]. }
split;[exact A|].
unfold limb;rewrite N.pow_1_r,N.mod_small.
- apply N.div_le_lower_bound;[discriminate|].
apply N.le_trans with (m:=radix32*(limb d 1*2^s));[apply N.mul_le_mono_l;exact L|].
rewrite N.mul_assoc;apply N.mul_le_mono_r;lia.
- apply N.div_lt_upper_bound;[discriminate|exact A].
Qed.
End Qz40b6.

Module Qz40b7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz40a5 Qz409f Qz409e Qz40b6 Qz11b Qz40a0.
Lemma digit_product (x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n (x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite <-(n2w_w2n x) at 1;rewrite <-(n2w_w2n y) at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in *;nia.
Qed.
Definition joined (x y:word 64):=word_or (word_lsl x 32) (word_or y (n2w 0)).
Lemma digit_join (x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change (w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite shift_left_digit by (try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in *;nia);unfold radix32;lia.
Qed.
Definition trial_word hi (x t v q r:word 64):=
trial radix32 hi (w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma capped_trial (x y z t v:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->
trial_word (w2n z*radix32+w2n y) x t v (n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold trial_word.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1) by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32) by reflexivity.
rewrite sub_value,digit_join,digit_product,P;try assumption.
- apply trial_max;unfold radix32 in *;lia.
- rewrite digit_product,digit_join,P by assumption;unfold radix32 in *;lia.
Qed.
Lemma step_borrow (x k q v:word 64):
w2n x<radix32 -> w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->
let p:=(q*v)%w in let t:=(x-k-masked p)%w in
let next:=(word_lsr p 32-word_asr t 32)%w in
borrow radix32 (w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite low_part,<-digit_product by assumption.
apply (borrow_digit x k p (masked p) (w2n q));try assumption.
- unfold p;rewrite digit_product by assumption;apply N.mul_le_mono_l;unfold radix32 in *;lia.
- apply low_part.
Qed.
Lemma trial_decrease hi x t v q r:
w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
trial_word hi x t v q r ->w2n r<radix32 ->
w2n(joined r x)<w2n(q*v)%w ->
trial_word hi x t v (q-n2w 1)%w (r+t)%w /\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H)) as Q.
rewrite digit_join,digit_product in C by assumption.
destruct(trial_step _ _ _ _ _ _ _ T R C H) as (P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1) by(rewrite sub_value;change(w2n(n2w 1:word 64)) with 1;lia).
split;[unfold trial_word;rewrite E,sum_value;[exact Step|unfold radix32,wrap in *;lia]|exact E].
Qed.
Definition exact_trial hi (x t v q:word 64):=
let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in
division_prefix y d 1 (w2n q) (y-w2n q*d).
Lemma trial_end hi x t v q r:
w2n x<radix32 ->w2n v<radix32 ->
trial_word hi x t v q r ->
(radix32<=w2n r \/ (w2n r<radix32 /\ w2n(q*v)%w<=w2n(joined r x))) ->
exact_trial hi x t v q.
Proof.
intros X V H C;apply (trial_correct _ _ _ _ _ _ _ V H).
destruct C as [C|(R&C)];[left;exact C|right].
rewrite digit_join,digit_product in C by (try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End Qz40b7.

Module Qz40b8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5 Qz40a8.
Lemma extend_down p w a i m x:i<m -> m<=17 ->
digits_at w p a (i+1) m ->w2n x=limb a i ->
digits_at (stored w (cell p i) x) p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite digit_stored by lia.
destruct (N.eqb_spec i j) as [->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16 /\
digits_at w (area base 144) (d*2^s) i 2.
Lemma stage_divisor base w a d s i x:i<2 ->staged base w a d s (i+1) ->
w2n x=limb (d*2^s) i ->
staged base (stored w (cell (area base 144) i) x) a d s i.
Proof.
intros I (((G&U&V)&Q)&T) X;split;[|apply extend_down;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
Qed.
Definition normalized_area base w a d s m i:=staged base w a d s 0 /\
digits_at w (area base 0) (a*2^s) i (m+1).
Lemma stage_dividend base w a d s m i x:i<=m ->m<=8 ->normalized_area base w a d s m (i+1) ->
w2n x=limb (a*2^s) i ->
normalized_area base (stored w (cell (area base 0) i) x) a d s m i.
Proof.
intros I M ((((G&U&V)&Q)&T)&A) X;split;[|apply extend_down;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite store_other by (apply cells_distinct;lia);auto.
Qed.
Lemma no_store_offset (p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma stage_first base w a d s m x:m<=8 ->staged base w a d s 0 ->
w2n x=limb (a*2^s) m ->
normalized_area base (stored w (cell (area base 0) m) x) a d s m m.
Proof.
intros M A X;apply stage_dividend;try assumption;[lia|split;[exact A|intros j J K;lia]].
Qed.
End Qz40b8.

Module Qz40b9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz40a5 Qz40a8 Qz40a9 Qz40b5 Qz40a4 Qz40b6 Qz40b8.
Definition shift_contract (n:N):spec:=tracked (fun vs _=>vs=[ValWord(n2w n)]) 200
(fun _ w v w'=>w'=w /\ exists s,v=ValWord(n2w s) /\ shift_case n s /\ 30<=s /\ s<=31).
Definition double_ops d:specs:=[(strlit "nlz32",shift_contract (limb d 1));(strlit "div64by32",tracked divide_inputs 4000 divide_result)].
Lemma double_ok F d:1<=limb d 1<=3 ->@specs_ok F (double_ops d).
Proof. intro P;apply specs_cons;[apply shift_value;lia|apply specs_cons;[apply divide_value|apply specs_nil]]. Qed.
Lemma right_op (x y:word 64) s: s<=32 ->
wordLang.word_sh ast.Lsr x (w2n (n2w 32-n2w s:word 64)%w)=Some y ->
y=word_lsr x (32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64 <=? 32-s) with false in E by(symmetry;apply N.leb_gt;change (32-s<64);lia).
rewrite Bool.andb_false_r in E;apply (f_equal (fun o=>match o with Some z=>z|None=>y end)) in E;symmetry;exact E.
Qed.
Lemma no_more i: i<wrap ->(if word_cmp Lower (n2w 0:word 64) (n2w i) then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply word_test_not in G;cbn [word_cmp] in G;rewrite lower_iff in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in *;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with
| H:wordLang.word_sh ast.Lsl _ (w2n(n2w ?s))=Some ?z |- _=>rewrite small_word in H by(unfold wrap;lia);apply left_shift in H;[subst z|lia]
| H:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply right_op in H;[subst z|lia]
end.
Lemma norm_step a i s (x y:word 64):0<i -> w2n x=limb a i ->w2n y=limb a (i-1) ->s<=32 ->
w2n(masked (word_or (word_lsl x s) (word_or (word_lsr y (32-s)) (n2w 0))))=limb (a*2^s) i.
Proof. intros I X Y S;pose proof(normalized_word a (i-1) s x y);replace(i-1+1) with i in H by lia;auto. Qed.
Definition norm_walk E top n (Inv:world->N->Prop) (l:env) (w:world) k:=
exists i,i<=n /\ l=upd (strlit "i") (ValWord (n2w i)) E /\ k+100*i<=top /\ Inv w (i+1).
Definition div_pair_code : panLang.prog 64 * panLang.prog 64 :=
ltac:(let p:=eval cbv [function_body body guestFn_divmnu] in (function_body guestFn_divmnu) in
match p with context[Seq (While ?g (Seq ?a (Dec (strlit "ujn") ?sh ?x ?r))) ?t]=>
exact (While g (Seq a (Dec (strlit "ujn") sh x r)),t) end).
Definition pair_env base m s j i top low:env:=
[(strlit "vsec",ValWord low);(strlit "vtop",ValWord top);
(strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0));
(strlit "j",ValWord(n2w j));(strlit "i",ValWord i);
(strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424));
(strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=
2<=m /\ m<=8 /\ a<radix32^m /\ 0<d /\ d<2^34 /\ shift_case (limb d 1) s /\ 30<=s /\ s<=31 /\ normalized_area base w a d s m 0.
Definition pair_loop a d:=forall base m s w k (kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w -> k<=6000 ->
(forall x,x<=long_price ->kx x) ->
(forall v u x,x<=long_price ->wg u=wg w ->digits_at u (area base 216) (a/d) 0 8 ->kr v u x) ->
goes (double_ops d) 38 (fst div_pair_code)
(pair_env base m s (m-2+1) (n2w 0) (digit_at w (area base 144) 1) (digit_at w (area base 144) 0)) w k kx
(fun _ _=>kx)
(fun l u x=>kept (double_ops d) 38 (snd div_pair_code) l u x kx (fun _ _=>kx) (fun _ _=>kx) kr) kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1 (limb d 1)) as [L|L];[destruct(N.le_gt_cases (limb d 1) 3) as [H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape ((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F (double_ops d) 40 _ _ _ _ _ (double_ok F d (conj L H)) long_decl eq_refl).
intros vs w kx kr Sh ((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as ((G&U&V)&Q).
unfold guestFn_divmnu,double_ops,shift_contract,div_call;cbn [function_body body].
one_step;do 2 (one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change ([ValWord(digit_at w (area base 560) 1)]=[ValWord(n2w(limb d 1))]).
rewrite <-(V 1 ltac:(lia) eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as <-;injection H1 as <-.
match goal with Y:_=w /\ exists s,_ |- _=>destruct Y as (->&s&Eq&SC&SL&SU);injection Eq as -> end.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (norm_walk l 3000 1 (fun z i=>wg z=wg w /\ staged base z a d s i))) end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,dividend_area;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1) with i by lia. apply stage_divisor;[lia|exact Inv|].
destruct Inv as (((_&_&V0)&_)&_).
apply norm_step;[lia|apply V0;lia|apply V0;lia|lia]. }
apply no_more in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (norm_walk l 5000 (m-1) (fun z i=>wg z=wg w /\ normalized_area base z a d s m i))) end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1) with m by lia.
match goal with |- normalized_area _ (stored ?v _ _) _ _ _ _ _=>assert(Y:staged base v a d s 0) end.
{
pose proof (stage_divisor base u a d s 0 (masked (word_lsl (word_at u (area base 560)) s)) eq_refl Inv) as Z.
rewrite no_store_offset in Z. apply Z. apply normalized_low;[|lia].
destruct Inv as (((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia) eq_refl);unfold digit_at in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in V0;exact V0. }
apply stage_first;[exact M|exact Y|].
apply normalized_top;[lia|exact A|destruct Y as (((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1) with j by lia. apply stage_dividend;[lia|exact M|exact Inv'|].
destruct Inv' as ((((_&UU&_)&_)&_)&_).
apply norm_step;[lia|apply UU;lia|apply UU;lia|lia]. }
apply no_more in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
rewrite (span_word m 2) by lia.
match goal with |- goes _ _ _ _ ?state ?cost _ _ _ _=>refine (Core base m s state cost kx kr _ _ Hx _) end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(stage_dividend base u' a d s m 0 (masked(word_lsl (word_at u' (area base 424)) s)) ltac:(lia) M Inv') as Z.
rewrite no_store_offset in Z. apply Z;apply normalized_low;[|lia].
destruct Inv' as ((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia) eq_refl);unfold digit_at in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0) in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+ rewrite Keep;exact Gu'.
+ exists (area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End Qz40b9.

Module Qz40ba.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5 Qz40a8 Qz40ab Qz409e Qz40b9 Qz40b4 Qz40b6.
Definition value_at w p j:=w2n(digit_at w p j).
Definition pair_at w p j:=value_at w p (j+1)*radix32+value_at w p j.
Definition quotient_window base a d j (w:world):=
digits_at w (area base 144) d 0 2 /\
digits_at w (area base 0) a 0 j /\
digits_at w (area base 216) (a/d) j 8 /\
value_at w (area base 0) j<radix32 /\ value_at w (area base 0) (j+1)<radix32 /\
exists q,division_prefix a d (radix32^j) q (pair_at w (area base 0) j).
Lemma two_digits_value d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(limb_decompose d 0) as E. rewrite N.pow_0_r,N.div_1_r in E.
change (0+1) with 1 in E;rewrite (limb_decompose d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma window_start base a d m s w:pair_ready base a d m s w ->
quotient_window base (a*2^s) (d*2^s) (m-1) w.
Proof.
intros (N&M&A&D&B&SC&SL&SU&(((_&Q)&V)&U)).
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as (_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0) in L;lia. }
assert(S:2^s<>0) by(apply N.pow_nonzero;lia).
assert(H0:a*2^s<radix32^(m-1)*(d*2^s)).
{ rewrite N.mul_assoc. apply N.mul_lt_mono_pos_r;[lia|].
apply N.lt_le_trans with (m:=radix32^m);[exact A|].
replace m with (N.succ(m-1)) at 1 by lia;rewrite N.pow_succ_r',N.mul_comm;apply N.mul_le_mono_l;exact R. }
assert(H:a*2^s/radix32^(m-1)<d*2^s) by (apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact H0]).
split;[exact V|]. split;[intros i I J;apply U;lia|]. split.
- intros i I J;rewrite Q by lia. unfold limb.
assert(Small:a*2^s/(d*2^s)<radix32^i).
{ apply N.div_lt_upper_bound;[nia|].
apply N.lt_le_trans with (m:=radix32^(m-1)*(d*2^s)).
- exact H0.
- rewrite (N.mul_comm (d*2^s));apply N.mul_le_mono_r;apply N.pow_le_mono_r;[discriminate|exact I]. }
rewrite N.Div0.div_0_l,N.div_small by exact Small;reflexivity.
- unfold pair_at,value_at. rewrite !U by lia.
split;[apply limb_small|split;[apply limb_small|]].
exists 0;apply division_start;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb (a*2^s) (m-1+1)*radix32+limb (a*2^s) (m-1)).
all:try (rewrite (two_digits_value _ (N.lt_trans _ _ _ H (proj1(normalized_divisor d s B SC SU)))) at 1;
unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+ rewrite <-E;exact H.
Qed.
Lemma window_step base a d j w w' q:
quotient_window base a d (j+1) w ->
digits_at w' (area base 144) d 0 2 ->
digits_at w' (area base 0) a 0 j ->
digits_at w' (area base 216) (a/d) (j+1) 8 ->
value_at w' (area base 0) j<radix32 ->
value_at w' (area base 0) (j+1)<radix32 ->
value_at w' (area base 216) j=q ->
division_prefix (pair_at w (area base 0) (j+1)*radix32+value_at w (area base 0) j)
d 1 q (pair_at w' (area base 0) j) ->
quotient_window base a d j w'.
Proof.
intros (_&U&_&_&_&p&P) V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(quotient_digit _ _ _ _ _ _ _ P D) as (Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct (N.eq_dec i j) as [->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
End Qz40ba.

Module Qz40bb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz40a5 Qz40b7 Qz409f Qz409e Qz40b6.
Definition difference (x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition take_digit x k q v:=masked(difference x k q v).
Definition next_borrow (x k q v:word 64):=
(word_lsr (q*v)%w 32-word_asr (difference x k q v) 32)%w.
Lemma two_subtract (x y z u v q:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->
w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->
exact_trial (w2n z*radix32+w2n y) x v u q ->
let a:=take_digit x (n2w 0) q u in
let k:=next_borrow x (n2w 0) q u in
let c:=take_digit y k q v in
let h:=next_borrow y k q v in
(z-h)%w=n2w 0 /\ w2n a<radix32 /\ w2n c<radix32 /\
division_prefix ((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u) 1
(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(step_borrow x (n2w 0) q u X (N.le_0_l _) Q U) as [A K].
destruct(step_borrow y k q v Y K Q V) as [C H].
destruct(subtract_pair radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D) as [E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h) in E. apply word_eq_w2n in E. rewrite E. word_ring.
Qed.
End Qz40bb.

Module Qz40bc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz40a5 Qz40a8 Qz40b9 Qz40ba Qz40b4.
Definition finish_state name E q (w0:world) x m0 n top (l:env) (w:world) k:=
exists i,m0<=i /\ i<=n /\ l=upd name (ValWord (n2w i)) E /\ k+100*(n-i)<=top /\
wg w=wg w0 /\ digits_at w q x 0 8.
Lemma finish_division base a d m s w k (kx:N->Prop) (kr:panSem.v 64->world->N->Prop) i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
digits_at w (area base 216) (a*2^s/(d*2^s)) 0 8 ->
k<=17*round_price+8000 ->
(forall x,x<=long_price ->kx x) ->
(forall r u x,x<=long_price ->wg u=wg w ->digits_at u (area base 216) (a/d) 0 8 ->kr r u x) ->
kept (double_ops d) 38 (snd div_pair_code) (pair_env base m s 0 i t v) w k kx
(fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite scaled_div in Q by (try apply N.pow_nonzero;lia).
unfold double_ops,pair_env,div_pair_code;cbn [snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>
apply(open_loop (finish_state (strlit "j") e (area base 216) w (a/d) (m-1) m (17*round_price+9000))) end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite digit_stored by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with (m:=radix32^m);[exact A|].
apply N.le_trans with (m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>
apply(open_loop (finish_state (strlit "i") e (area base 216) w (a/d) 0 2 (17*round_price+11000))) end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite (store_other u' (area base 352) j' _ (area base 216) z) by (apply cells_distinct;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold long_price,after;lia|exact Gw'|exact Qw'].
Qed.
End Qz40bc.

Module Qz40bd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz40a5 Qz40a8 Qz40a9 Qz40b9 Qz40ba Qz40b4 Qz40b6 Qz40bc.
Definition round_body:=match fst div_pair_code with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0 (l:env) (w:world) k:=
exists j i, j<m /\ wg w=wg w0 /\
l=pair_env base m s j i (digit_at w (area base 144) 1) (digit_at w (area base 144) 0) /\
quotient_window base (a*2^s) (d*2^s) j w /\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k (kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->
quotient_window base (a*2^s) (d*2^s) j w ->
k+round_price*j<=17*round_price+7900 ->
(forall x,x<=long_price ->kx x) ->
kept (double_ops d) 37 round_body
(pair_env base m s j i (digit_at w (area base 144) 1) (digit_at w (area base 144) 0))
w (after k 4) kx kb (rounds base a d m s w0) kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as (N&M&A&D&B&SC&SL&SU&_).
unfold div_pair_code;cbn [fst snd].
apply(open_loop (rounds base a d m s w)).
{ exists (m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1) with (m-1) by lia;exact(window_start _ _ _ _ _ _ Ready).
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx (after k' 4));fin Hx|unfold pair_env;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply (Step base m s w j i u k' kx);assumption.
- apply no_more in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as (_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0) in L;lia. }
destruct Win as (_&_&Q&_).
refine (finish_division base a d m s u (after k' 4) kx kr i (digit_at u (area base 144) 1) (digit_at u (area base 144) 0) N M D A R Q _ Hx _).
+ unfold after;lia.
+ intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End Qz40bd.

Module Qz40be.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz40a5 Qz40b7 Qz409f Qz409e Qz40b6 Qz40a8 Qz40ba Qz40bb.
Definition put_cell w p i x:=stored w (cell p i) x.
Definition write_pair base w j a c q:=
let un:=area base 0 in let qp:=area base 216 in
put_cell (put_cell (put_cell (put_cell w un j a) un (j+1) c) qp j q) un (j+2) (n2w 0).
Lemma put_read w p i j c:i<=16 ->j<=16 ->
digit_at (put_cell w p i c) p j=if i=?j then c else digit_at w p j.
Proof. exact(digit_stored w p i j c). Qed.
Lemma put_outside w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->
digit_at (put_cell w (area base x) i c) (area base y) j=digit_at w (area base y) j.
Proof. intros;apply store_other;apply cells_distinct;assumption. Qed.
Lemma write_window base a d j w (lo hi q:word 64):
j<8 ->quotient_window base a d (j+1) w ->
w2n lo<radix32 ->w2n hi<radix32 ->
division_prefix (pair_at w (area base 0) (j+1)*radix32+value_at w (area base 0) j) d 1 (w2n q) (w2n hi*radix32+w2n lo) ->
quotient_window base a d j (write_pair base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false) by(intros;apply N.eqb_neq;assumption).
pose proof Win as (V&U&Q&_).
assert(A:value_at (write_pair base w j lo hi q) (area base 0) j=w2n lo).
{ unfold write_pair,value_at. rewrite put_read by lia.
rewrite E,put_outside by lia.
rewrite !put_read by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at (write_pair base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold write_pair,value_at. rewrite put_read by lia.
rewrite E,put_outside by lia.
rewrite put_read,N.eqb_refl by lia;reflexivity. }
apply(window_step _ _ _ _ _ _ (w2n q) Win).
- intros i I Y;unfold write_pair;rewrite !put_outside by lia;apply V;lia.
- intros i I Y;unfold write_pair. rewrite put_read by lia.
rewrite E,put_outside by lia.
rewrite !put_read by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold write_pair;rewrite put_outside,put_read by lia.
rewrite E,!put_outside by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold write_pair,value_at;rewrite put_outside,put_read,N.eqb_refl by lia;reflexivity.
- unfold pair_at at 2;rewrite C,A;exact D.
Qed.
Lemma write_exact base a d j w (q:word 64):
j<8 ->d<radix32^2 ->quotient_window base a d (j+1) w ->
let un:=area base 0 in let vn:=area base 144 in
let x:=digit_at w un j in let y:=digit_at w un (j+1) in let z:=digit_at w un (j+1+1) in
let u:=digit_at w vn 0 in let v:=digit_at w vn 1 in
w2n q<radix32 ->exact_trial (pair_at w un (j+1)) x v u q ->
let a0:=take_digit x (n2w 0) q u in
let k:=next_borrow x (n2w 0) q u in
let c:=take_digit y k q v in
let h:=next_borrow y k q v in
(z-h)%w=n2w 0 /\ quotient_window base a d j (write_pair base w j a0 c q) /\
digit_at (write_pair base w j a0 c q) vn 0=u /\ digit_at (write_pair base w j a0 c q) vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as (V&U&_&Y&Z&_).
assert(X:w2n x<radix32) by(unfold x,un;rewrite U by lia;apply limb_small).
assert(A:w2n u=limb d 0) by(apply V;lia).
assert(C:w2n v=limb d 1) by(apply V;lia).
destruct(two_subtract x y z u v q X Y Z ltac:(rewrite A;apply limb_small) ltac:(rewrite C;apply limb_small) Q E) as (T&L&H&D).
split;[exact T|]. split.
- apply write_window;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-two_digits_value in D by exact B;exact D.
- unfold write_pair,vn;split;rewrite !put_outside by lia;reflexivity.
Qed.
End Qz40be.

Module Qz40bf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz40a5 Qz40b7 Qz409f Qz409e Qz40b6 Qz40a8 Qz40ba Qz40bb Qz40b9 Qz40bd Qz40be Qz40a4.
Definition estimating E w0 hi x top low bound (l:env) (w:world) k:=
exists q r g,w=w0 /\ trial_word hi x top low q r /\
(g=false ->exact_trial hi x top low q) /\
l=upd (strlit "again") (ValWord (n2w (if g:bool then 1 else 0))) (upd (strlit "rhat") (ValWord r) (upd (strlit "qhat") (ValWord q) E)) /\
k+60*(w2n q+(if g then 1 else 0))<=bound.
Lemma ixs j:
(n2w j+n2w 2:word 64)%w=n2w (j+1+1) /\
(n2w j+n2w 2-n2w 1:word 64)%w=n2w (j+1) /\
(n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite <-!word_add_n2w. replace (n2w 2:word 64) with (n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=
ltac:(let p:=eval cbv [round_body div_pair_code fst] in round_body in
match p with context[Dec (strlit "k") ?sh ?x ?r]=>exact(Dec (strlit "k") sh x r) end).
Definition estimated_env base m s h i w q r:env:=
[(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r);
(strlit "qhat",ValWord q);(strlit "ujn2",ValWord(digit_at w (area base 0) h));
(strlit "ujn1",ValWord(digit_at w (area base 0) (h+1)));
(strlit "ujn",ValWord(digit_at w (area base 0) (h+1+1)))]++
pair_env base m s h i (digit_at w (area base 144) 1) (digit_at w (area base 144) 0).
Definition discard_trial l:=drop_name (strlit "ujn") (drop_name (strlit "ujn1")
(drop_name (strlit "ujn2") (drop_name (strlit "qhat")
(drop_name (strlit "rhat") (drop_name (strlit "again") l))))).
Definition after_estimate a d:=forall base m s w0 h i w k (kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop) q r cost,
pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->
quotient_window base (a*2^s) (d*2^s) (h+1) w ->
k+round_price*(h+1)<=17*round_price+7900 ->
(forall x,x<=long_price ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->
exact_trial (pair_at w (area base 0) (h+1)) (digit_at w (area base 0) h)
(digit_at w (area base 144) 1) (digit_at w (area base 144) 0) q ->
kept (double_ops d) 37 after_trial (estimated_env base m s h i w q r)
w (after cost 4) kx kb (fun l=>rounds base a d m s w0 (discard_trial l)) kr.
Theorem one_exact a d:after_estimate a d -> one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as (N&M&A&D&B&SC&SL&SU&_).
destruct(normalized_divisor d s B SC SU) as (Bound&Top).
assert(Room:k+round_price<=17*round_price+7900) by(unfold round_price in *;lia).
assert(Hx':forall x,x<=k+round_price ->kx x) by(intros;apply Hx;unfold long_price,round_price in *;lia).
remember (j-1) as h. assert(j=h+1) by lia;subst j;clear Heqh.
pose proof Win as (V&U&_&Y&Z&p&R).
set(x:=digit_at w (area base 0) h).
set(y:=digit_at w (area base 0) (h+1)).
set(z:=digit_at w (area base 0) (h+1+1)).
set(t:=digit_at w (area base 144) 1).
set(v:=digit_at w (area base 144) 0).
change (w2n y<radix32) in Y. change (w2n z<radix32) in Z.
assert(X:w2n x<radix32) by(unfold x;rewrite U by lia;apply limb_small).
assert(T:w2n t<radix32) by(unfold t;rewrite V by lia;apply limb_small).
assert(VV:w2n v<radix32) by(unfold v;rewrite V by lia;apply limb_small).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite (N.mul_comm radix32),<-two_digits_value by exact Bound. exact(proj1 R). }
destruct(ixs h) as (Ix&Iy&Iz).
unfold round_body,div_pair_code,double_ops,pair_env;cbn [fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1) with h in * by lia;rewrite ?Ix,?Iy,?Iz in *;fold x y z t v in H2 |- *.
2,3:apply word_test_not in H2;cbn [word_cmp] in H2;rewrite lower_iff in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2 (conj Y T))]. }
1:apply word_test in H2;cbn [word_cmp] in H2;rewrite lower_iff in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply left_shift in Sh;[subst w1|reflexivity].
2:match goal with H:divide_result _ _ _ _ |- _=>destruct H as (u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as <- <- <-;injection Ret as E;try rewrite E end.
all:match goal with |-goes _ _ (While _ _) ?e _ _ _ _ _ _=>apply(open_loop (estimating e w (pair_at w (area base 0) (h+1)) x t v (k+257698043000))) end.
1:{ exists (n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(capped_trial x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64)) with 4294967295;unfold after;lia. }
2:{ assert(QR':trial_word (pair_at w (area base 0) (h+1)) x t v q0 r0).
{ apply trial_div;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change (w2n z<w2n t) in H2;unfold radix32 in *;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR')) as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1 (q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
1-6:repeat match goal with
| E:wordLang.word_sh ast.Lsl _ _=Some ?o |- _=>apply left_shift in E;[subst o|reflexivity]
| E:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply word_test in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_lt in E
| E:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply word_test_not in E;cbn [word_cmp] in E;rewrite lower_iff in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n (?q*_ )%w, R0:w2n ?r<w2n (n2w 4294967296) |- _=>
destruct(trial_decrease _ _ _ _ _ _ X T VV Tr R0 C) as (Tr'&Drop);assert(Nq:w2n q<>0) by (intro Eq;rewrite digit_product,Eq,N.mul_0_l in C by (try exact VV;exact(proj1(proj2 Tr)));lia);
exists (q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]] end.
1-4:match goal with T0:trial_word _ _ _ _ ?q ?r |- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply (trial_end _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _ (proj1(proj2 Tr)) End);lia.
Qed.
End Qz40bf.

Module Qz40c0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz3f7a Qz3f7b Qz40a5 Qz40b7 Qz409f Qz409e Qz40b6 Qz40a8 Qz40ba Qz40bb Qz40b9 Qz40bd Qz40be Qz40a4 Qz40bf.

Definition borrow_env base m s h w q r i b:env:=
(strlit "k",ValWord b)::estimated_env base m s h (n2w i) w q r.
Definition borrow_loop base m s h w q r k (l:env) (u:world) cost:=
let un:=area base 0 in let vn:=area base 144 in
let x:=digit_at w un h in let y:=digit_at w un (h+1) in
let v:=digit_at w vn 0 in let t:=digit_at w vn 1 in
let low:=take_digit x (n2w 0) q v in
let b1:=next_borrow x (n2w 0) q v in
let high:=take_digit y b1 q t in
let b2:=next_borrow y b1 q t in
let w1:=put_cell w un h low in let w2:=put_cell w1 un (h+1) high in
(l=borrow_env base m s h w q r 0 (n2w 0) /\ u=w /\ cost<=k+257698043100) \/
(l=borrow_env base m s h w q r 1 b1 /\ u=w1 /\ cost<=k+257698043300) \/
(l=borrow_env base m s h w q r 2 b2 /\ u=w2 /\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as (N&M&A&D&B&SC&SL&SU&_).
destruct(normalized_divisor d s B SC SU) as (Bound&Top).
assert(Room:k+round_price<=17*round_price+7900) by(unfold round_price in *;lia).
assert(Hx':forall x,x<=k+round_price ->kx x) by(intros;apply Hx;unfold long_price,round_price in *;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn [List.app].
lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
apply(open_loop (borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e [(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,pair_env;cbn [List.app];enter' Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
1,2:apply (f_equal (fun o=>match o with Some y=>y|None=>n2w 0 end)) in Sh,Sh0;cbv beta iota in Sh,Sh0;subst w1 w2.
- rewrite (word_add_n2w 0 h),N.add_0_l.
right;left;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- rewrite (word_add_n2w 1 h),(N.add_comm 1 h).
pose (low:=take_digit (digit_at w (area base 0) h) (n2w 0) q (digit_at w (area base 144) 0)).
pose proof(put_read w (area base 0) h (h+1) low ltac:(lia) ltac:(lia)) as R1.
rewrite (proj2 (N.eqb_neq h (h+1)) ltac:(lia)) in R1.
pose proof(put_outside w base 0 144 h 1 low ltac:(lia) ltac:(lia) ltac:(lia)) as R2.
unfold digit_at in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof (write_exact base (a*2^s) (d*2^s) h w q ltac:(lia) Bound Win Q End) as Post.
cbv zeta in Post;destruct Post as (TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,round_price in *;lia].
+ rewrite TT in H;exfalso;apply H;reflexivity.
+ rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
* match type of V0 with digit_at ?u _ _ = _ =>
transitivity (pair_env base m s h (n2w 2) (digit_at u (area base 144) 1) (digit_at u (area base 144) 0))
end;[rewrite V0,V1;reflexivity|reflexivity].
* split;[exact Win'|unfold after,round_price in *;lia].
Qed.
End Qz40c0.

Module Qz40c1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz119 Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz265 Qz3f78 Qz3f79 Qz32d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qz40b3 Qz40c0 Qz40bf Qz40bd.

Theorem sharp_blob_price F:
@fine_budget F statement_steps (function_body guestFn_calculate_blob_gas_price) 6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End Qz40c1.

Module Qz40c2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz3f78 Qz3f79 Qz32d Qz3f7a Qz3f7b Qz3f7c Qz114 Qz3f8e.
Import Qz10d.
Import Qz3f8f Qz3f83 Qz116 Qz106 Qz263 Qz265 Qz657 Qz656 Qz81 Qz26b Qz264 Qz1d0 Qz26d.
Import Qz3f90 Qz3f91 Qz125 Qz64e Qz64d Qzb1 Qz197 Qz64a Qz8e Qz505 Qz651 Qz64f Qz652 Qz64b Qz650 Qz104 Qz63f Qz63e Qzb0 Qza8 Qz119 Qz653 Qz654 Qz655 Qzfc Qz127.
Import Qz3f7d Qz3f92 Qz3f8b.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import Qz3ffe.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz40c1.
(** * The phase of run_attempt with the price of calculate_blob_gas_price from the values of its division
    The price of is_valid_versioned_hashes is a parameter, like those of state_init, payload_header and execute_block. *)
Definition blob_price:N:=6000000000000100.
Definition blob_slots:=List.fold_left lower_price (List.map strlit ["calculate_excess_blob_gas";"validate_header"]) (slot_table |+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent guest_table guestAst.
Lemma blob_gas_decl:decl_of (strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (function_body guestFn_calculate_blob_gas_price) quad.
Proof. look_up. Qed.
Local Opaque guest_table guestAst.
Lemma blob_slots_sound F:@normal_env F (normal_lookup blob_slots).
Proof. unfold blob_slots;apply lower_prices_sound;exact(put_body_bound _ _ _ _ _ _ (slot_table_sound F) blob_gas_decl (@sharp_blob_price F)). Qed.
Definition blob_header_price:N:=10883585092138164305554.
Example blob_header_checked:normal_lookup blob_slots (strlit "validate_header")=Some blob_header_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque blob_slots.
Definition blob_static f:=if bool_decide(f=strlit "validate_header") then Some blob_header_price else if bool_decide(f=strlit "validate_headers") then Some headers_price else if bool_decide(f=strlit "nodedb_build") then Some database_price else capped_static_prices f.
Definition blob_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") then Some vh else
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else blob_static f.
Definition blob_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f]) else option_map static_cost (blob_static f).
Definition blob_pending vh si ph eb (f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes") then vh else pending_price si ph eb f.
(** Everything but is_valid_versioned_hashes, state_init, payload_header and execute_block. *)
Definition blob_attempt_rest:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote blob_phase_open (function_body guestFn_run_attempt)=Some(blob_attempt_rest,List.map strlit ["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque blob_static.
Lemma blob_phase_agree vh si ph eb f:quoted_by (blob_pending vh si ph eb) (blob_phase_open f) (blob_phase_prices vh si ph eb f).
Proof.
unfold blob_phase_open,blob_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:V,(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,blob_pending,pending_price;cbn [fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem blob_phase_affine vh si ph eb:normal_quote (blob_phase_prices vh si ph eb) (function_body guestFn_run_attempt)=Some(blob_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (blob_phase_agree vh si ph eb) _ _ blob_attempt_structure) as Eq.
rewrite Eq;change(Some(blob_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(blob_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent blob_static.
Lemma blob_static_sound F:@normal_env F blob_static.
Proof.
intros f args p sh n D;unfold blob_static;
destruct(bool_decide(f=strlit "validate_header")) eqn:B.
{ apply bool_decide_spec in B;subst f;intros [= <-];exact(blob_slots_sound F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers")) eqn:C.
{ apply bool_decide_spec in C;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(headers_work F) as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build")) eqn:G.
{ apply bool_decide_spec in G;subst f;intros [= <-];rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;exact(database_work F). }
exact(capped_static_sound _ _ _ _ _ D).
Qed.
Local Opaque blob_static blob_attempt_rest.
Theorem blob_reached_attempt {F} root (start:state 64 F) vh si ph eb:
reached_budget root start versioned_program vh ->
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (blob_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(reached_quote_sound root start _ (blob_phase_prices vh si ph eb) _ _ _ (default_loops _) (blob_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold blob_phase_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply everywhere_reached;exact(blob_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem blob_attempt_phase vh:covered_budget versioned_program vh ->phase_ok Attempt (blob_attempt_rest+vh).
Proof. intro V;refine(covered_map _ _ _ (covered_both _ _ covered_setup V));intros input ctxt s0 k (_ & Vh);cbv zeta;intros a b c A B C;exact(blob_reached_attempt _ _ vh a b c Vh A B C). Qed.
End Qz40c2.

Module Qz40c3.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz2e9 Qz432 Qzc8c.

Definition decode_room (gs:fmap varname(v 64)):N:=
match FLOOKUP gs (strlit "heap_ptr") with
| Some (Val (panSem.Word p))=>if w2n p<=?w2n heap_limit then w2n heap_limit-w2n p else w2n heap_limit+400
| _=>w2n heap_limit+400 end.

Theorem rlp_grows {F}(s t:state 64 F) ret:
code s=guest_table -> evaluate(rlp_decoder,s)=(Some(panSem.Return ret),t) ->
decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros C E.
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path & R & _ & Bind).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Bind) as (last & End & Mem);rewrite E in End;injection End as <-.
pose proof(prefix_heap_slot _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans (reached_code _ _ _ _ R) C) as Ca.
rewrite evaluate_eqn in Bind;cbn [evaluate_body] in Bind.
change (extra.OPT_MMAP (eval a) [Const(n2w 400)]) with (Some [ValWord(n2w 400:word 64)]) in Bind;cbn beta iota in Bind.
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate Bind].
destruct (clock a=?0) eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct (evaluate(b,_)) as [[r|] mid] eqn:Call;[destruct r|];try discriminate Bind.
destruct (_ && _)%bool eqn:Sh;[|discriminate Bind].
destruct (evaluate(after_tx_alloc,_)) as [r last] eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(heap_alloc_return(set_locals ls(dec_clock a))mid (n2w 400) _ Ca Arg Call)as(p & Hp & Room & Upper & _ & _ & G).
assert(A:allocated_through (w2n(heap_next p (n2w 400))) (globals mid)).
{ exists (heap_next p (n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in Tail end.
assert(C1:code first=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(returning_marked_heap_floor after_tx_alloc first last _ ret C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A Tail) as (h & Ptr & Grow & Hi).
unfold decode_room;unfold heap_key in Same.
change (FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p)) in Hp.
rewrite (f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn [ValWord];rewrite (proj2(N.leb_le _ _)Hi).
change (w2n (n2w 400:word 64)) with 400 in Room.
destruct(w2n p<=?w2n heap_limit)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=function_body guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _ (Dec _ _ _ (Seq c _))=>c|_=>Skip end.
Local Lemma wrapper_result {F} (s t:state 64 F) :
code s=guest_table ->evaluate(wrapper_call,s)=(None,t) ->
exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret /\decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,function_body,guestFn_decode_transaction in E;cbn [body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct(lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP guest_table(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(rlp_decoder,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L) as ->.
destruct(evaluate(rlp_decoder,set_locals ls(dec_clock s))) as [[r|] z] eqn:Call;try destruct r;try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
exists v;split;[cbn [set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(rlp_grows (set_locals ls(dec_clock s)) z v C Call)].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E].
destruct(_ && _)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(eval _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;discriminate E.
Qed.
Import Qz207.
Local Lemma assigned_handler_flow {F} dst tag key h f args:
@ordinary_run F h -> @ordinary_run F (Call(Some(Some dst,Some(tag,(key,h)))) f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[res|] u];[destruct res|];try solve[injection E as <- _;exact I].
- destruct dst;destruct(negb _) in E;[injection E as <- _;exact I|];destruct(is_valid_value _ _ _ _) in E;injection E as <- _;exact I.
- destruct(bool_decide _) in E;[|injection E as <- _;exact I];destruct(FLOOKUP _ _) in E;[|injection E as <- _;exact I].
destruct(_ && _)%bool in E;[exact(IH _ _ _ E)|injection E as <- _;exact I].
Qed.
Local Lemma raise_flow {F} id e:@ordinary_run F (Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _) in E;[destruct(eval _ _) in E;[destruct(_ && _)%bool in E|]|];injection E as <- _;exact I. Qed.
Theorem decoder_grows {F}(s t:state 64 F) ret:
code s=guest_table -> evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A) as (y & z & _ & B & ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st) in * end.
change(evaluate(Seq wrapper_call (panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z)) in B.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0)) as [[r|] v] eqn:Call.
{ injection B as -> _;assert(H:@ordinary_run F wrapper_call) by (apply assigned_handler_flow;apply raise_flow);exact(False_rect _ (H st0 v _ Call)). }
rename B into Tail.
destruct(wrapper_result st0 v M Call) as (rv & Assigned & Growth).
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;rewrite Assigned in Tail;destruct(_ <=? _) in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End Qz40c3.

Module Qz40c4.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz40c3 Qz432 Qz1857 Qz30a Qz263 Qz102 Qzf6 Qz3ffe Qz6f.
Lemma decode_cap gs:decode_room gs<=w2n heap_limit+400.
Proof.
unfold decode_room;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma decode_kept gs gs':decode_room gs<w2n heap_limit+400 ->
(forall low,allocated_through low gs -> allocated_through low gs') ->
decode_room gs'<=decode_room gs.
Proof.
unfold decode_room;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n heap_limit)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep (w2n p) (ex_intro _ p (conj H (conj (N.le_refl _) Le))))as(h&P&L&U).
rewrite P;cbn [ValWord];rewrite(proj2 (N.leb_le _ _) U);lia.
Qed.
Definition row_tail:=match snd versioned_loop_parts with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma row_grows {F}(s t:state 64 F) res: (res=None \/ res=Some panSem.Continue) ->
code s=guest_table ->evaluate(snd versioned_loop_parts,s)=(res,t) ->
decode_room(globals t)+400<=decode_room(globals s).
Proof.
intros Resume C E.
unfold versioned_loop_parts,versioned_program,function_body,guestFn_is_valid_versioned_hashes in E;cbn [body snd] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as [->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|destruct Resume as [->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as [->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as [->| ->];discriminate E].
destruct(_ && _)%bool in E;[|destruct Resume as [->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st)) as [r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(decoder_grows(set_locals ls(dec_clock s))z _ C R)as Grow.
change (decode_room(globals z)+400<=decode_room(globals s)) in Grow.
change (decode_room(globals last)+400<=decode_room(globals s)).
assert(Kept:decode_room(globals last)<=decode_room(globals z)).
{ apply decode_kept;[pose proof(decode_cap(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st) in Body end.
assert(C1:code first=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
exact(resuming_marked_heap_floor row_tail first last low res C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Old Body ltac:(destruct Resume as [->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition hashes_loop:=While (fst versioned_loop_parts) (snd versioned_loop_parts).
Theorem hashes_priced F:@fine_budget F statement_steps hashes_loop
(statement_steps hashes_loop+(statement_steps hashes_loop+slot_row_price)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+decode_room(globals u)/400).
assert(B:k<=statement_steps hashes_loop+(statement_steps hashes_loop+slot_row_price)*rank s).
{ unfold hashes_loop.
eapply(ranked_fine_work statement_steps (fst versioned_loop_parts) (snd versioned_loop_parts)
(fun st j=>mapped st /\j=rank st) slot_row_price);
[|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u (Map & ->) G Nz Tick Step NT.
split;[intros h;exact(slot_row_work F (dec_clock st) res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(row_grows (dec_clock st) u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map) Step) as Growth end;
change (decode_room(globals u)+400<=decode_room(globals st)) in Growth;unfold rank;lia.
all:exact(conj(mapped_preserved _ (dec_clock st) _ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(decode_cap(globals s))as U;change(w2n heap_limit)with 2952790016 in U;lia.
Qed.
End Qz40c4.

Module Qz40c5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qz70 Qza Qzb Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6.
Import Qz1c Qz1c7 Qz3f75 Qz3f76.
Import Qz10 Qz25 Qz21f Qz11 Qz3f77 Qz3f78 Qz3f79 Qz32d Qz3f7a Qz3f7b Qz3f7c Qz114 Qz3f8e.
Import Qz10d.
Import Qz3f8f Qz3f83 Qz116 Qz106 Qz263 Qz265 Qz657 Qz656 Qz81 Qz26b Qz264 Qz1d0 Qz26d.
Import Qz3f90 Qz3f91 Qz125 Qz64e Qz64d Qzb1 Qz197 Qz64a Qz8e Qz505 Qz651 Qz64f Qz652 Qz64b Qz650 Qz104 Qz63f Qz63e Qzb0 Qza8 Qz119 Qz653 Qz654 Qz655 Qzfc Qz127.
Import Qz3f7d Qz3f92 Qz3f8b.
Open Scope N_scope.
Open Scope hol_string_scope.
Import Qz3ffe Qz40c4.
Definition heap_extra (g:exp 64)(b:prog 64):=Some((statement_steps(While g b)+slot_row_price)*decoder_rows).
Definition heap_versioned_price:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using heap_extra (fun _=>None) versioned_program=Some heap_versioned_price.
Proof. vm_compute;reflexivity. Qed.
Theorem heap_versioned_work F:@fine_budget F statement_steps versioned_program heap_versioned_price.
Proof.
refine(@normal_quote_using_sound F heap_extra (fun _=>None) _ versioned_program heap_versioned_price _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold versioned_program,function_body;cbn [guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(hashes_priced F).
Qed.
Definition heap_phase_static f:=if bool_decide(f=strlit "is_valid_versioned_hashes") then Some heap_versioned_price else if bool_decide(f=strlit "validate_header") then Some slot_header_price else if bool_decide(f=strlit "validate_headers") then Some headers_price else if bool_decide(f=strlit "nodedb_build") then Some database_price else capped_static_prices f.
Definition heap_phase_prices si ph eb f:=
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else heap_phase_static f.
Definition heap_phase_open f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f]) else option_map static_cost (heap_phase_static f).
Definition heap_attempt_phase_price:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote heap_phase_open (function_body guestFn_run_attempt)=Some(heap_attempt_phase_price,List.map strlit ["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque heap_phase_static.
Lemma heap_phase_prices_agree si ph eb f:quoted_by (pending_price si ph eb) (heap_phase_open f) (heap_phase_prices si ph eb f).
Proof.
unfold heap_phase_open,heap_phase_prices;destruct(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,pending_price;rewrite ?E,?P;cbn [fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem heap_phase_affine si ph eb:normal_quote (heap_phase_prices si ph eb) (function_body guestFn_run_attempt)=Some(heap_attempt_phase_price+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (heap_phase_prices_agree si ph eb) _ _ heap_attempt_structure) as Eq.
rewrite Eq;change(Some(heap_attempt_phase_price+(si+(ph+(eb+0))))=Some(heap_attempt_phase_price+si+ph+eb));f_equal;lia.
Qed.
Local Transparent heap_phase_static.
Lemma heap_phase_static_sound F:@normal_env F heap_phase_static.
Proof.
intros f args p sh n D;unfold heap_phase_static;destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:A.
{ apply bool_decide_spec in A;subst f;intros [= <-];destruct attempt_decls as (_ & _ & _ & V);rewrite V in D;injection D as _ <- _;exact(heap_versioned_work F). }
destruct(bool_decide(f=strlit "validate_header")) eqn:B.
{ apply bool_decide_spec in B;subst f;intros [= <-];exact(slot_table_sound F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers")) eqn:C.
{ apply bool_decide_spec in C;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(headers_work F) as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build")) eqn:G.
{ apply bool_decide_spec in G;subst f;intros [= <-];rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;exact(database_work F). }
exact(capped_static_sound _ _ _ _ _ D).
Qed.
Local Opaque heap_phase_static heap_attempt_phase_price.
Theorem heap_reached_attempt {F} root (start:state 64 F) si ph eb:
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (heap_attempt_phase_price+si+ph+eb).
Proof.
intros Si Ph Eb;refine(reached_quote_sound root start _ (heap_phase_prices si ph eb) _ _ _ (default_loops _) (heap_phase_affine si ph eb)).
intros f ps p sh n D;unfold heap_phase_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply everywhere_reached;exact(heap_phase_static_sound _ _ _ _ _ _ D Price).
Qed.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d.
Theorem heap_attempt_phase:phase_ok Attempt heap_attempt_phase_price.
Proof. refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(heap_reached_attempt _ _ a b c A B C). Qed.
End Qz40c5.

Module Qz40c6.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
(** * Entries of destroy_storage inside increment_nonce *)
Section TrackCache.
Context (cacheTag:storage_pin).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).




Definition no_destroy(l:list funname)f:=in_list l f &&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).


















End TrackCache.
End Qz40c6.

Module Qz40c7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1193 Qz163 Qz505 Qz2c1 Qz12c Qzd Qzb Qz118c Qz1e Qzc58 Qz2ef Qza0 Qza1 Qz1dd Qz1d0 Qz822 Qzf Qz1197 Qz170 Qz1a0 Qzdfe Qz1e2 Qz1194 Qzc7 Qz9b.

Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz10b5.
Import Qzd Qz1ed1 Qzb Qz1ed5 Qz1ed4 Qzd6c Qz63c Qz1d1 Qz1e Qze13 Qz2ef Qz311 Qz95a Qza1 Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qza01 Qz84f Qz1e2.

Import Qz2596.
Import Qz10b6 Qz1ed2 Qz1196 Qz1195 Qzdfe Qz1a0 Qz9b Qz12dc Qz959 Qz483.
Import alignment.
Import Qzdaa Qza0.
Import Qz31df Qz3279 Qz3274 Qz31d3 Qz3169 Qzd81.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1cd0 Qz2593 Qz2594 Qz2585 Qz243b Qz2360 Qz2118 Qz2290 Qz223d Qz1a70 Qz2623 Qz2595 Qz2597 Qz228d Qz2172 Qzd77 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz118c Qz1eda Qzd6c Qz11a8 Qz1e Qz95b Qze13 Qz959 Qz1abf Qz1abb Qz2ef Qz7ca Qz1dd Qz1d0 Qz130e Qz31e6 Qz31d8 Qz327a Qz205c Qz1e3 Qzf Qz1197 Qz15 Qz2586 Qz2e21 Qza01 Qz84f Qz1a0 Qz1e2 Qz190b Qz1ed3 Qz1ede.
Import Qz310 Qz957 Qz794 Qz33f Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd0 Qz3bd6 Qz403e Qz403f Qz40c6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
(** * Entries of destroy_storage inside move_ether *)
Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qz248.excluded_entry mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qz248.excluded_entry(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qz248.excludes_site(fun a=>negb(separated mark outside a))allow root=true.


End Unique.
Section Receiver.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq receiver_add(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.



End Receiver.
Section Walk.
Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in family_of move.
Definition move_commit key account(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p &&negb(transfer_prefix_site p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=same_digest p commit.
Example move_through_table:forallb(through_entry [strlit "modify_state_commit"] commit_mark(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_through:Qz248.excludes_site commit_mark(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_marked:commit_mark commit=true.
Proof. vm_compute;reflexivity. Qed.
Example receiver_point_table:forallb(Qz248.excluded_entry receiver_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.




Example other_point_table:forallb(Qz248.excluded_entry other_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_move:Qz248.excludes_site other_point(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.


Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.



Example move_destroy_table:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qz248.excludes_site destroy_mark(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).
Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.


End Walk.
End Qz40c7.

Module Qz40c8.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qzdfe Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.

Import Qz2360 Qz8e.
Import Qzb Qz96 Qz4c7 Qz40c6 Qz40c7 Qz1193 Qz1194.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
(** * Bodies that read one account, copy it, change the copy and commit it *)
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation copy:=(copy_local_account(strlit "a")).
Definition writer_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")].
Definition writer_body(T:prog 64):prog 64:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq copy T).
Definition writer_point(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=strlit "addr") &&bool_decide(v=strlit "a")
|_=>false end.
Lemma writer_point_shape p:writer_point p=true ->p=writer_commit.
Proof.
destruct p;try discriminate;cbn[writer_point].
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
(** ** The path to a body, step by step from the root *)
Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p /\u=s \/exists p1 s1,child_run p s p1 s1 /\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1 & s1 & First & Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Definition late_run {F}lower p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma late_reached {F}lower p(s:state 64 F)q u:late_run lower p s ->reached p s q u ->late_run lower q u.
Proof.
intros L R;induction R as[|a v q u R IH E];[exact L|intros r t Run].
pose proof(Qz7d9.child_exit_clock _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
destruct(evaluate(a,v))as[r0 t0]eqn:Z;pose proof(IH _ _ Z);cbn[snd]in X;lia.
Qed.
Lemma step_seq {F}a b(s:state 64 F)mark q u:mark(Seq a b)=false ->mark q=true ->reached(Seq a b)s q u ->
reached a s q u \/exists m,evaluate(a,s)=(None,m) /\reached b m q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[now left|right;eauto].
Qed.
Lemma step_call {F}key sh f args b(s:state 64 F)(mark:prog 64->bool)q u:mark(DecCall key sh f args b)=false ->mark q=true ->reached(DecCall key sh f args b)s q u ->
(exists body ls rt,Qz1d0.entry_call s f args body ls rt /\reached body(set_locals ls(dec_clock s))q u) \/
exists body ls rt val m,Qz1d0.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\shape_of val=sh /\shape_of val=rt /\
reached b(set_var key val(set_locals(locals s)m))q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[left;eauto 7|right;do 5 eexists;repeat split;eauto].
Qed.
Definition amount_shaped {F}(s:state 64 F):Prop:=
(forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->shape_of v=Comb[One;One;One;One]) /\
(forall v,FLOOKUP(locals s)(strlit "h")=Some v ->shape_of v=One) /\
(forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One).
Record changed_copy {F}(hp:word 64)(s u:state 64 F):Prop:=Build_changed_copy
{ copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;copy_bytes:be u=be s;
copy_address:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");
copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");
copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");
copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");
copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->has_word s(strlit "a")hp ->w2n hp+56<=2952790016 ->
amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in family_of getter.
Local Example point_table:forallb(Qz248.excluded_entry writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qz248.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key (strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key (strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=guest_table ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qz248.excluded_reach _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Lemma changed_copy_refl {F}hp(s:state 64 F):changed_copy hp s s.
Proof. constructor;reflexivity. Qed.
Lemma changed_copy_trans {F}hp(s t u:state 64 F):changed_copy hp s t ->changed_copy hp t u ->changed_copy hp s u.
Proof. intros[A1 A2 A3 A4 A5 A6 A7 A8][B1 B2 B3 B4 B5 B6 B7 B8];constructor;try congruence;intros a W;rewrite(B8 a W);exact(A8 a W). Qed.
Lemma changed_store {F}(s t:state 64 F)hp off e(W:N):off+W<=56 ->w2n hp+56<=2952790016 ->has_word s(strlit "a")hp ->
(forall w,eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e,s)=(None,t) ->changed_copy hp s t.
Proof.
intros Fit Room Ptr Width Run.
assert(Off:w2n(hp+n2w off)%w=w2n hp+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(increment_eval s _ hp(n2w off)Ptr).
destruct(bounded_store_effect _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(framed_sound _ (Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold outside_interval;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in family_of(function_body guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example copy_table:forallb(Qz248.excluded_entry writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qz248.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=guest_table ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qz248.excluded_reach _ _ copy_table copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:
mapped s ->has_word s(strlit "addr")addr ->amount_shaped s ->
(forall en loaded value,reached body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
has_word w(strlit "addr")addr /\has_word w(strlit "a")hp /\fresh_output loaded w hp next /\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,Qz1d0.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter /\has_word(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs & Args & Lookup & _);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
destruct(Qz2e9.unary_entry_value _ _ _ _ _ _ _ _ (proj1 writer_callees) Lookup)as(x & E & Name & ->).
injection E as <-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b & ls & rt & En & In)|(b & ls & rt & value & loaded & En & ReadRun & Shape & Ret & AtCopy)].
{ destruct(Arg _ _ _ En)as(-> & _);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> & AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp & Heap & Align & Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var (strlit "a") value (set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var (strlit "a") value (set_locals(locals s)loaded))in *.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied & Copy & Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(local_account_copy_globals before copied (strlit "a")hp Mb Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy (seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n heap_limit)with 2952790016 in Limit;lia).
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am & Ha & Em).
split;[|split];intros x0 W.
- rewrite(framed_sound (strlit "amount") copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(framed_sound (strlit "h") copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(run_keeps_key (strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
assert(Address:has_word w(strlit "addr")addr).
{ unfold has_word;rewrite La,(framed_sound (strlit "addr") copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:has_word w(strlit "a")hp)by(unfold has_word;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(heap_next hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn [set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+ exact High.
- constructor.
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
(** The result for the whole group, from any entry after state_init *)
Definition other_commit p:=invokes(strlit "modify_state_commit")p &&negb(writer_point p).
Section Pinned.
Context (cacheTag:storage_pin).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qz248.excludes_site destroy_mark(no_destroy reach)body=true.
Hypothesis site_table:forallb(Qz248.excluded_entry other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qz248.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d (s:S) ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz15.entry_call boot initialized_attempt_tail d ->reached initialized_attempt_tail d body s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->late_run lower body s ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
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
assert(Read:forall g z val,reached body s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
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

pose proof(indexed_transfer_lookup g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ account_block_key g bs ca \/
table_resident_key_at g tx 8 20 ca /\table_resident_key_at g bs 72 20 ca).
{ destruct(readable_key_reads bs tx msg fence first g ca Kg (proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(key_facts_of_lookup g bs tx ca (proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(root_getter_rows_placed input ctxt initial k lower initialized_attempt_tail d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items ca val ws item kb
D Origin Map Root (reached_trans _ _ _ _ _ _ Rd At) U P (conj Place Rows) Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(account_snapshot_trans s g z bs tx (account_snapshot_frame s s g bs tx E(account_snapshot_start s bs tx))
(get_account_snapshot_mode input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia) Floor (proj1 Ig) ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through [strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qz125c.entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qz248.excluded_reach _ _ site_table body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2: destruct Case as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh0 & Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in *.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:has_word u(strlit "addr")ca).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn [extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(path_code _ _ (proj1 M) _ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz & Snap).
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
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(account_snapshot_trans s z u bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:pinned_bundle cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(world_bundle cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).

assert(ReadTx:separated_account_commit_key tx ca \/created_key u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(cache_slot_below_block u ws bs item(proj1 Cache)Placed)as(Base & Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(pin_floor tx cacheTag)inner ws item kb ca
Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(readable_reserved _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d (s:S) ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces boot ws ->w2n(block_key_address bs)+64<=w2n log ->
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>readable_key bs tx msg fence first u ca in
reached Qz15.entry_call boot frame_dispatch_call d ->reached frame_dispatch_call d body s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->has_word s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->late_run lower body s ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=guest_table)as C.
destruct dispatch_after_init_checked as(Closed & Base & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Root)as(q & st & Q & Init & From).
pose proof(reached_selected tail_marker _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first
D Init (reached_trans _ _ _ _ _ _ From Rd) U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End Qz40c8.

Module Qz40c9.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qz2c1.
Import Qzd39.
Import Qzd71.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import Qz9f8 Qzaff.
Import ffi.


Import Qz17ec.
Import Qzd6e.
Import Qz14bb.

Import Qz1532.

Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a.
Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.

Import Qz1f99.


Import Qz1f9b Qz18d0 Qz1519 Qz1517 Qz1f92 Qz1455.
Import Qz1f9c Qz1f93 Qzaff Qz15af Qz1f9d.
Import Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz2ef Qz30c Qza14 Qza16 Qzd39 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9.
Import Qz1865 Qz1839 Qzd7b Qz1448 Qz1459 Qz3c6.
Import Qz1306 Qzd Qz257 Qzb Qz150d Qz45e Qzd35 Qz1e Qz1dd Qz9ab Qz1d0 Qzf Qz9ca Qzd14 Qzc7.
Import Qzd8a Qzd89 Qza12 Qz819 Qzd75 Qz145a Qzd7f Qz89e Qz84d Qzc45 Qz1bd Qzdee Qzd6c Qzd71 Qz12c Qz96 Qz2be Qzd77 Qz15 Qz1e3.
Import Qz130e Qzc46 Qz1f5c Qz1f58 Qz30f0 Qz1866 Qza0c Qz1a0 Qz7ca Qz848 Qzd16 Qz847.
Import Qz8a6 Qz222d Qz248 Qz9af Qzc42 Qz1cd5 Qz20f7 Qzd79 Qzd78 Qz8a5 Qz9b Qz9c3 Qz30f1 Qz30ef Qz1857 Qz432 Qz30a Qz3174 Qz150b Qz19be Qz1fdd Qz36ee Qzeba Qz9b0.
Import HostMemory.
Import Qz36eb Qz36ef Qz36ec.

Import Qz1564 Qz1583 Qz14ff Qz1f9b.
Import Qz36f7 Qz36f8 Qz3700 Qz116e Qze6a Qze6d Qzdff.


Import Qz3701 Qz3fb7.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


(** * The merge of the withdrawals, reached at any time
    [withdrawal_merge_entry] asks that the whole call of process_withdrawals returns. Here the merge is only reached; this is
    what a bound on the work of a run needs, as the run may stop later. *)
Definition inc_mark (p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition below_inc (f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g))
["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(excluded_entry inc_mark below_inc)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq Qz9ab.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\
e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site inc_mark below_inc Qz9ab.fresh_tx_call=true /\
excludes_site inc_mark below_inc (While withdrawal_guard withdrawal_iteration)=true /\excludes_site inc_mark below_inc (function_body guestFn_incorporate_tx_into_block)=true /\inc_mark withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F) p:code s=guest_table ->excludes_site inc_mark below_inc p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(excluded_reach _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free))) in Bad;discriminate Bad. Qed.
Lemma inc_lookup:FLOOKUP guest_table(strlit "incorporate_tx_into_block")=Some([],(function_body guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_merge {F}(s u:state 64 F):code s=guest_table ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E & _)|[In|(t & E & Later)]].
- discriminate E.
- destruct(discard_head _ _ _ _ _ In)as[(_ & E)|(b & ls & rt & (vs & A & L & T) & Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite inc_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
refine(no_inc _ _ _ _ (proj1(proj2(proj2 inc_free))) Deep);exact C.
- exfalso;refine(no_inc _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq withdrawal_merge panLang.Skip) s) (seq_right_run _ _ _ _ E))) _ Later);vm_compute;reflexivity.
Qed.
Theorem reached_withdrawal_merge input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start withdrawal_stmt u ->reached withdrawal_stmt u withdrawal_merge en ->lower<=clock en ->
has_word u(strlit "pl")pl ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)nibble_key=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n sponge_frontier<=w2n pl ->w2n nibu+64<=w2n pl ->
w2n bs+80<=w2n(block_key_address bs) ->
prior_withdrawal_catalog u bo arr pl rows n bs cell ->
exists s idx w buf pins directory floor,reached Qz15.entry_call start wb s /\reached wb s withdrawal_merge en /\w_bs w=bs /\
withdrawal_tables en bo arr idx w /\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor /\
active_block_transaction_tables en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
pinned_sources en(w_ts w)pins /\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\
FLOOKUP(globals en)nibble_key=Some(ValWord nibu) /\w2n nibu+64<=floor /\w2n sponge_frontier<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(pc & ls & sh & (vs & Args & Look & Tick) & R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pl;rewrite Pl in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in * end.
assert(AtBody:reached withdrawal_stmt u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Pls:has_word s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=guest_table)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx (proj1 inc_free) In)|].
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(path_clock_bound _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(fresh_passive_withdrawal_state start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid lower M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
(* sk key address: installed at the initialized tail and kept up to the withdrawal body *)
assert(Key:w_buf w=block_key_address bs).
{ assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct withdrawal_key_checks as(BadW & Kw).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' & Bs' & Sk').
pose proof(path_code _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
destruct sys_cut_checks as(_ & Kt & Ball & _).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(reached_keeps_key _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs')))by(rewrite(proj2(reached_keeps_key _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(reached_keeps_key _ _ Tall _ _ _ _ (proj1 Mu) Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(dec_head _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & G1 & Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(dec_head _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & G2 & Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(dec_head _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & G3 & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in * end.
assert(Cbx:code b=guest_table)by exact(path_code _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E & _)|[In|(en' & Loop & Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx (proj1(proj2 inc_free)) In)|].
assert(Cex:code en'=guest_table)by exact(path_code _ _ Cbx _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq (While withdrawal_guard withdrawal_iteration) panLang.Skip) b) (seq_right_run _ _ _ _ Loop))).
pose proof(tail_merge _ _ Cex Later)as <-.
assert(BodyLoop:reached wb s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) LocalLoop));exact Nu).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor (proj2 FloorRange) BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz9ab.fresh_tx_call=true) _ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer keybuf) keybuf more rs zs I). }
assert(Initial:withdrawal_complete_catalog b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(catalog_commit_at_frame bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:withdrawal_complete_catalog en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia) Before Fit ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) lower D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
assert(We:withdrawal_complete_tables suffix stop en bo arr idx w).
{ apply(withdrawal_loop_complete suffix stop input ctxt s0 k out bo arr idx w rows (w2n n) lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb Passive) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(withdrawal_code_read_pins en w suffix stop Source)as(pins & Offsets & Pin).
assert(Nib0:FLOOKUP(globals en)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) CallerMerge));exact Nu).
pose proof Complete as((Wen & (Gen & _)) & Cen).
assert(MergeKey:FLOOKUP(globals en)builder_key=Some(ValWord keybuf))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BufName).
destruct(withdrawal_key_at_merge en bo arr idx w Wen(initialized_withdrawal_key_address input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId & KeyLow & KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(reached_trans _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End Qz40c9.

Module Qz40ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz45f Qz1511 Qz1512 Qz13fb Qz146e Qz9cc.
Import Qz14b6 Qz1516 Qz14a4 Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz13fa Qz7b2 Qz7b0 Qz7b1 Qz9f1 Qzd89 Qz7ca Qz257 Qzb1b Qza1 Qz9af.
Import Qz1480 Qz1556 Qz1521 Qz14bb Qzd77.
Import alignment.
Import Qz155d Qz1532 Qz14d4 Qz1508 Qz1509 Qz14ff Qz14eb.
Import Qz1506.
Theorem timed_index_change input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
separated_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
catalog_directory z top directory more records zones /\
catalog_table_snapshot z top (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) more records zones /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a) /\
retains_account_write u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(initialized_catalog_index_transfer input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
exact Cut.
Qed.
End Qz40ca.

Module Qz40cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz45f Qz1511 Qz1512 Qz13fb Qz146e Qz9cc.
Import Qz14b6 Qz14a4 Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz13fa Qz7b2 Qz7b0 Qz7b1 Qz9f1 Qzd89 Qz7ca Qz257 Qzb1b Qza1 Qz9af.
Import Qz1521 Qz14a5 Qz1480.
Import Qz1481 Qz1528 Qz14bb Qzd77 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz1483 Qz144c Qz1516.
Import alignment.

Import Qz1537 Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qzf0f Qz145a Qz1534 Qza01 Qz14f9 Qz14d4 Qz1508 Qz14eb Qz1509 Qz14ff Qz1532.

Import Qz7f1 Qz795 Qz1d5 Qzf Qzd Qz1d0 Qz1dd Qz248 Qzb Qz1e3 Qz12c Qz459.
Import Qz13ee Qz825 Qz1bd Qzc4 Qz509.
Import Qz144d Qz144c Qz7b2 Qz505 Qz9c9.
Import Qz144e Qz1453 Qz848 Qz89e Qzd89 Qz819 Qz96 Qz2c1 Qzc7 Qz257.
Import Qz1480 Qz1481 Qz1482 Qz99 Qz1d1 Qz8b Qz147f Qz9f1 Qz7fa.
Import Qz7b1 Qza0 Qz1513 Qz1483 Qz14a5 Qz14a4 Qz5cd.
Import Qz192 Qz7f8 Qz1514 Qz7f7.
Import Qz1564 Qz3fbe Qz40ca.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root (s:state 64 F) P:
code s=guest_table ->timed_calls lower root s P (listed_builder_call withdrawal_account_changes) ->
timed_calls lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold listed_builder_call in Reader;apply existsb_exists in Reader as(name & In & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name [strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:state_frame fin=state_frame en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item);exact(pure_frame (function_body guestFn_htab_item) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_memeq);exact(comparison_preserves_frame en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq);exact(pure_frame (function_body guestFn_u256_eq) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
Qed.

Theorem withdrawal_timed_scan input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached system_incorporate_call en builder_incorporation_call b ->
state_frame b=state_frame en ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first ->
state_frame first=state_frame b ->
evaluate(While outer_guard account_scan_body,first)=(None,mid) ->lower<=clock mid ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
withdrawal_scan_catalog en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
withdrawal_empty_outer mid /\
active_block_transaction_tables mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).

pose proof(path_code _ _ C _ _ B)as Cb.


pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog). }
assert(Step:timed_frame lower builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower account_scan_body x Q Cx (fun _=>false) account_scan_writer (timed_account_calls lower _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime (Gu & Pu & Present & Cell & Current).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(catalog_indexed_get_code u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
destruct(timed_index_change input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
refine(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(timed_frame_loop lower builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm & Pins & _ & Value & _).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End Qz40cb.

Module Qz40cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz7b0 Qz7b1 Qz2ab Qz9f1 Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz3fb7 Qz3fc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Ltac dec_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem withdrawal_prep_origin {F}(inc st:state 64 F):
code inc=guest_table ->reached system_incorporate_call inc prep_storage_scan st ->
exists b first z outer,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\eval z outer_table_arg=Some outer /\st=set_var (strlit "outer") outer z /\reached builder_incorporation_call b storage_outer_tail z.
Proof.
intros Ci Path;destruct site_marks as(_ & N1 & N2).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(prep_storage_scan=system_incorporate_call)in E;rewrite <-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_prep t st q (none_code _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(prep_storage_scan=builder_incorporation_call)in E;rewrite <-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2. dec_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_prep _ _ _ Cf loop_scope In5). }
destruct(dec_head _ _ _ _ _ _ _ In5)as[(E & _)|(outer & Vo & _ & In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=guest_table)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e & r & Sp & Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_ & E)|[In7|(w & Ew & In7)]].
- exact E.
- destruct(assign_head _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite <-Sp in In7;exact(no_prep _ _ _ (none_code _ (set_var(strlit "outer")outer z) _ Cz Ew) Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac scan_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(dec_head _ _ _ _ _ _ _ H)as[(E & _)|(v & V & G & R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem withdrawal_scan_origin {F}(inc st:state 64 F):
code inc=guest_table ->reached system_incorporate_call inc builder_storage_scan st ->
exists b first z,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\reached builder_incorporation_call b (While outer_guard account_scan_body) first /\state_frame first=state_frame b /\
evaluate(While outer_guard account_scan_body,first)=(None,z) /\reached builder_incorporation_call b storage_outer_tail z /\reached storage_outer_tail z builder_storage_scan st.
Proof.
intros Ci Path;destruct scan_site_marks as(_ & N1 & N2).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)].
{ change(builder_storage_scan=system_incorporate_call)in E;rewrite <-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
destruct scan_incorporation_split as(q & Sq & Xq).
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_scan t st q (none_code _ _ _ Cb Et) Xq Later). }
destruct(discard_head _ _ _ _ _ In3)as[(E & _)|(body2 & ls2 & rt2 & (vs2 & A2 & L2 & Tick2) & In4)].
{ change(builder_storage_scan=builder_incorporation_call)in E;rewrite <-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=function_body guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_ && _)%bool in L2;[injection L2 as <- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in *.
assert(Enter2:reached builder_incorporation_call b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1 & g2 & g3 & Sb);rewrite E2,Sb in In4,Enter2.
scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in * end.
assert(Fc:state_frame first=state_frame b)by reflexivity.
assert(Cf:code first=guest_table)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2 (seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E & _)|[In5|(z & Ez & In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(no_scan _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _ (seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End Qz40cc.

Module Qz40cd.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qz2c1.
Import Qzd39.
Import Qzd71.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import Qz9f8 Qzaff.
Import ffi.


Import Qz17ec.
Import Qzd6e.
Import Qz14bb.

Import Qz1532.

Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a.
Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98 Qz1029 Qz3e77.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.

Import Qz1f99.


Import Qz1f9b Qz18d0 Qz1519 Qz1517 Qz1f92 Qz1455.
Import Qz1f9c Qz1f93 Qzaff Qz15af Qz1f9d.
Import Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz2ef Qz30c Qza14 Qza16 Qzd39 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9.
Import Qz1865 Qz1839 Qzd7b Qz1448 Qz1459 Qz3c6.
Import Qz1306 Qzd Qz257 Qzb Qz150d Qz45e Qzd35 Qz1e Qz1dd Qz9ab Qz1d0 Qzf Qz9ca Qzd14 Qzc7.
Import Qzd8a Qzd89 Qza12 Qz819 Qzd75 Qz145a Qzd7f Qz89e Qz84d Qzc45 Qz1bd Qzdee Qzd6c Qzd71 Qz12c Qz96 Qz2be Qzd77 Qz15 Qz1e3.
Import Qz130e Qzc46 Qz1f5c Qz1f58 Qz30f0 Qz1866 Qza0c Qz1a0 Qz7ca Qz848 Qzd16 Qz847.
Import Qz8a6 Qz222d Qz248 Qz9af Qzc42 Qz1cd5 Qz20f7 Qzd79 Qzd78 Qz8a5 Qz9b Qz9c3 Qz30f1 Qz30ef Qz1857 Qz432 Qz30a Qz3174 Qz150b Qz19be Qz1fdd Qz36ee Qzeba Qz9b0.
Import HostMemory.
Import Qz36eb Qz36ef Qz36ec.

Import Qz1564 Qz1583 Qz14ff Qz1f9b.
Import Qz36f7 Qz36f8 Qz3700 Qz116e Qze6a Qze6d Qzdff.


Import Qz3701 Qz3fb7.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import Qz3ed6 Qz3e78 Qz37db Qz40c9 Qz40cb Qz3fc7 Qz1481 Qz40cc Qz1e3 Qz3fb9 Qz32e0 Qz7b0 Qz7b1 Qz9f1 Qzd7f Qzd37 Qz3eca Qz30f Qz1480 Qz7fa Qz144c Qz3e8d Qz1455.
Local Opaque evaluate.
Theorem wd_exit input ctxt s0 k high u inc b first mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start high ->saved_pair_words Qz15.entry_call start high ->
payment_seeds start high ->later_transaction_returns start(high+1) ->
reached Qz15.entry_call start wb u ->reached wb u system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first ->
state_frame first=state_frame b ->evaluate(While outer_guard account_scan_body,first)=(None,mid) -> high+1<=clock mid ->
withdrawal_empty_outer mid /\ exists bs pl rows n bo arr tx log builder,active_block_transaction_tables mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3.
pose proof(path_clock_bound _ _ _ _ Path)as T4.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(block_call_site start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(history_crossed_at bb (strlit "process_withdrawals") withdrawal_stmt caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ R1))as T5.
destruct(history_done_at input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(later_counted input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")withdrawal_stmt caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1 & _ & _ & _ & _ & Sw & Low & Sp & _) & _) _ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached withdrawal_stmt caller wb (set_locals ls(dec_clock caller))).
{ unfold calls_here in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(reached_withdrawal_merge input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs
(reached_trans _ _ _ _ _ _ Ent Path) ltac:(lia) Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)
as(s & idx & w & buf & pins & directory & floor & Root & To & Eq & W & [KB _ _ Arr Al Hi _] & Group & Pin & Off & Catalog & Nib & NibFloor & SpongeFloor).
destruct(withdrawal_timed_scan input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor
D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low) Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia) Group Pin Catalog NibFloor SpongeFloor)as(E & G).
split;[exact E|do 9 eexists;exact G].
Qed.
End Qz40cd.

Module Qz40ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz7b0 Qz7b1 Qz2ab Qz9f1 Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz3fb7 Qz3fc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz40c9 Qz40cc Qz14a4 Qz14a3.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Example wd_prep_cut:
forallb(cut_entry inc_mark prep_mark below_prep)(functions guestAst)=true /\
before_cut inc_mark prep_mark below_prep wb=true /\
before_cut inc_mark prep_mark below_prep prep_storage_scan=false /\
guest_sites inc_mark wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:
forallb(cut_entry inc_mark scan_mark below_prep)(functions guestAst)=true /\
before_cut inc_mark scan_mark below_prep wb=true /\
before_cut inc_mark scan_mark below_prep builder_storage_scan=false /\
guest_sites inc_mark wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz40ce.

Module Qz40cf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f1 Qz795 Qz1d5 Qzf Qzd Qz1d0 Qz1dd Qz248 Qz7fa Qzb Qz1e3 Qz12c Qz459.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13ee Qz825 Qz1bd Qzd89 Qzc4 Qz509.
Import Qz144d Qz144c Qz7f7 Qz7b2 Qzc7 Qz505 Qz9c9.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz144e Qz1453 Qz848 Qz89e Qzd89 Qz819 Qz96 Qz2c1 Qzc7 Qz257.
Import Qz1480 Qz1481 Qz1482 Qz99 Qz1d1 Qz8b Qz147f Qz9f1 Qz7fa.
Import Qza0.
Import Qz3fb7 Qz1e Qzd7f Qz3fb6 Qz13fa Qza12 Qzd7b Qzf0f Qzd81 Qzc45 Qza0c Qz1c0.
Lemma from_return_only {F}(s t:state 64 F) e q:reached (panLang.Return e) s q t ->q=panLang.Return e /\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque guest_table evaluate.
Lemma withdrawal_outer_bound {F}(z:state 64 F) outer bs pl rows n bo arr tx log builder:
withdrawal_empty_outer z ->active_block_transaction_tables z bs pl rows n bo arr tx log builder ->eval z outer_table_arg=Some outer ->
bounded_count_at (set_var (strlit "outer") outer z) (strlit "outer") 0.
Proof.
intros M(hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _ & (Items & _) & _) V.
destruct(row_binding_member z tx tx_rows fresh (Build_record_table 32 20 24 8) Rows ltac:(cbn;tauto))as(pre & r & post & Is & Row).
assert(Rdy:instance_ready z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_ & Cell) & _).
destruct M as(tx0 & tab & T0 & (_ & Sl) & Zero).
rewrite Ts in T0;injection T0 as <-.
change(gas_cell z tx 32=Word(table_address r)) in Cell;rewrite Cell in Sl;injection Sl as <-.
destruct Rdy as(_ & _ & _ & _ & _ & _ & _ & _ & Cases).
assert(Slot:leaf_table_slot z (table_address r) 24 (n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay & _)|(pos & next & (( (Lay & _) & _) & _))];
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dom & _) & _);exact Dom. }
assert(Out:outer=ValWord(table_address r)).
{ unfold outer_table_arg in V;cbn [eval extra.OPT_MMAP] in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _) in V;[|discriminate V];unfold gas_cell in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as <-;reflexivity. }
subst outer;exists(table_address r),(n2w 0);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact (N.le_refl 0)].
Qed.

Lemma stopped_loop {F} (s t:state 64 F) g p q:
eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough (q=While g p /\ t=s) by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _ =>
first [constr_eq H Zero;fail 1| rewrite Zero in H;injection H as <-;contradiction] end.
Qed.
Lemma no_withdrawal_inner {F}(s t:state 64 F):
withdrawal_empty_outer s ->reached storage_outer_tail s builder_storage_scan t ->False.
Proof.
intros (tx & tab & Ts & Slot & Count) Run;rewrite storage_tail_shape in Run.
destruct(dec_head _ _ _ _ _ _ _ Run)as[(E & _)|(v & Read & _ & Prep)];[discriminate E|].
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E & _)|[At|(mid & AssignCap & Tail)]];[discriminate E|apply assign_head in At as(E & _);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn [set_outer_count evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold table_length_arg in LoadedValue;cbn[eval]in LoadedValue;rewrite(increment_eval _ _ _ (n2w 24) O)in LoadedValue.
change(mem_load One (tab+n2w 24)%w (memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E & _)|[At|(last & Reset & Finish)]];[discriminate E|apply assign_head in At as(E & _);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E & _)|[At|(x & _ & End)]];[discriminate E| |apply from_return_only in End as(E & _);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[reset_outer_index evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
cbn[outer_guard Qz147e.table_guard eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(stopped_loop _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End Qz40cf.

Module Qz40d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz16 Qzd Qzf Qz1e Qzeb Qz1d0 Qz1e3 Qz1dd Qz248 Qz30f Qz310 Qz9b0 Qz15 Qz1e2 Qz7b0 Qz7b1 Qz2ab Qz9f1 Qz147f Qz1480 Qz1481 Qz1482 Qzffe Qzb Qz33f Qz342 Qza0.
Import Qz3fb7 Qz3fc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4043 Qz40c9 Qz14a4 Qz14a3 Qz1513.
Import lemmas.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with
| Seq (panLang.Call _ f [panLang.Load _ (Op _ [Var Global g;panLang.Const k]);_]) _=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24)
| _=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) && negb(bool_decide(f=strlit "incorporate_tx_into_block")) && below_inc f.
Example wd_merge_cut:
forallb(cut_entry inc_mark wd_m wd_sub)(functions guestAst)=true /\
before_cut inc_mark wd_m wd_sub wb=true /\
before_cut inc_mark wd_m wd_sub merge_program=false /\
forallb(excluded_entry wd_m wd_sub)(functions guestAst)=true /\
excludes_site wd_m wd_sub builder_incorporation_call=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import Qz7a8.
Example wd_inside:exists left right,merge_program=Seq left right /\excludes_site wd_m wd_sub left=true /\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem wd_enter_merge {F}(inc st:state 64 F):
code inc=guest_table ->reached system_incorporate_call inc merge_program st ->
exists b t,reached system_incorporate_call inc builder_incorporation_call b /\
state_frame b=state_frame inc /\evaluate(builder_incorporation_call,b)=(None,t) /\
state_frame st=state_frame t /\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_ & _ & _ & Closed & No).
destruct(discard_head _ _ _ _ _ Path)as[(E & _)|(body & ls & rt & (vs & A & L & Tick) & In2)];[discriminate E|].
assert(E1:body=function_body guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in *.
assert(Cb:code b=guest_table)by exact Ci.
assert(Enter:reached system_incorporate_call inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached system_incorporate_call inc builder_incorporation_call b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E & _)|[In3|(t & Et & Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E & _)|[Next|(last & El & End)]].
+ rewrite E in Mark;discriminate Mark.
+ destruct(discard_head _ _ _ _ _ Next)as[(E & _)|(p & ls' & rt' & (vals & _ & Look & _) & Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=guest_table)by exact Ct.
destruct wd_inside as(l & r & Eq & X & Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_ & ->)|[Left|(m & Run & Right)]].
* split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
* pose proof(excluded_reach _ _ Closed _ _ _ _ Ce X Left);congruence.
* pose proof(excluded_reach _ _ Closed _ _ _ _ (none_code _ _ _ Ce Run) Y Right);congruence.
+ pose proof(excluded_reach _ _ Closed (panLang.Return(panLang.Const(n2w 0))) _ _ _ (none_code _ _ _ Ct El) eq_refl End);congruence.
Qed.
End Qz40d0.

Module Qz40d1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f1 Qz795 Qz1d5 Qzf Qzd Qz1d0 Qz1dd Qz248 Qz7fa Qzb Qz1e3 Qz12c Qz459.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13ee Qz825 Qz1bd Qzd89 Qzc4 Qz509.
Import Qz144d Qz144c Qz7f7 Qz7b2 Qzc7 Qz505 Qz9c9.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz144e Qz1453 Qz848 Qz89e Qzd89 Qz819 Qz96 Qz2c1 Qzc7 Qz257.
Import Qz1480 Qz1481 Qz1482 Qz99 Qz1d1 Qz8b Qz147f Qz9f1 Qz7fa.
Import Qza0.
Import Qz3fb7 Qz1e Qzd7f Qz3fb6 Qz13fa Qza12 Qzd7b Qzf0f Qzd81 Qzc45 Qza0c Qz1c0.
Lemma from_return_only {F}(s t:state 64 F) e q:reached (panLang.Return e) s q t ->q=panLang.Return e /\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque guest_table evaluate.

Import Qz19c8 Qza01 Qz1839 Qzd78 Qzd79 Qzd81 Qzd71 Qzd69 Qzd08.
(** The merge invariant is parameterized by the endpoint of a protected interval.
    Only the key workspace needs protection here, so use its actual 64 bytes. *)
Definition key_end_anchor (bs:word 64):word 64:=n2w(w2n(block_key_address bs)-64).
Theorem withdrawal_top {F}(s:state 64 F) bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
exists hp old fresh,top_state s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)
bs tx (key_end_anchor bs) old fresh /\ List.Forall2(represents_block_row s tx)tx_rows fresh /\
(forall r,List.In r fresh ->instance_ready s hp r).
Proof.
intros(hp & old & fresh & Ptr & Al & Lim & _ & _ & Bs & Ts & Old & Tx & Nd & Group & Fit).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
assert(Key:owns (block_key_address bs) 64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo & _ & Hi).
assert(End:w2n(key_end_anchor bs)+128=w2n(block_key_address bs)+64).
{ unfold key_end_anchor;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(block_key_address bs)-64<2^64);pose proof(w2n_lt (block_key_address bs))as Bound;change(w2n(block_key_address bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r (List.in_or_app _ _ _ (or_intror R))))]. }
unfold top_state;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(row_binding_member s tx tx_rows fresh spec Tx In)as(pre & r & post & Is & Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r (List.in_or_app _ _ _ (or_introl R))))|].
split;[exact(seed_runtime_group s hp owns _ Group)|];split;[exact Nd|];split.
+ intros q In b len c k (-> & ->) Seg;unfold receipt_region_size;rewrite End.
replace(w2n(block_key_address bs)+64-w2n(block_key_address bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+ split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End Qz40d1.

Module Qz40d2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz7f1 Qz795 Qz1d5 Qzf Qzd Qz1d0 Qz1dd Qz248 Qz7fa Qzb Qz1e3 Qz12c Qz459.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13ee Qz825 Qz1bd Qzd89 Qzc4 Qz509.
Import Qz144c Qz4043.
Definition outer_cap(p:prog 64):bool:=match p with
|Dec k _ (panLang.Load One(Op _ [Var Local j;_])) _=>bool_decide(k=strlit "cap" /\j=strlit "outer")
|_=>false end.
Example outer_cap_closed:forallb(excluded_entry outer_cap merge_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:outer_cap site=true.
Lemma wd_cap_past_union {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->
code s=guest_table ->excludes_site outer_cap merge_helper p=true ->exists t,reached(Seq p q)s q t /\reached q t site dest.
Proof.
intros R C Closed;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[exfalso;pose proof selected as Mark;rewrite <-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma wd_cap_decl_tail {F}(s dest:state 64 F) name sh e q:reached(Dec name sh e q)s site dest -> outer_cap(Dec name sh e q)=false ->
exists v,eval s e=Some v /\reached q (set_var name v s)site dest.
Proof.
intros R No;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[exfalso;pose proof selected as Mark;rewrite <-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem wd_cap_empty {F}(s dest:state 64 F):
code s=guest_table ->(forall st,reached body s outer_stage st ->withdrawal_empty_outer st) ->
site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(wd_cap_past_union _ _ _ _ R (path_code _ _ C _ _ Start) eq_refl)as(middle & To & Rest);
pose proof(reached_trans _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts & tab & Ts & Slot & Count).
destruct(wd_cap_decl_tail _ _ _ _ _ _ R eq_refl)as(v & Read & A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(field_load "ts" 32)=Some v)in Read end.
rewrite(field_load_value _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(wd_cap_decl_tail _ _ _ _ _ _ A eq_refl)as(b & _ & B).
intros cap LoadedValue.
rewrite Same in B.
destruct(reach_first _ _ _ _ B)as[(_ & <-)|(piece & u & E & Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) E)as Visit.
assert(Cu:code u=guest_table)by(eapply path_code;[|exact Visit];exact(path_code _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(excluded_reach _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with has_word ?st _ _=>change(mem_load One (tab+(n2w 24+n2w 0))%w (memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
reflexivity.
Qed.
End Selected.
Theorem wd_cap_zero {F}(s:state 64 F):
code s=guest_table ->(forall st,reached body s outer_stage st ->withdrawal_empty_outer st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(wd_cap_empty merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End Qz40d2.

Module Qz40d3.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755.
Import Qz19bc Qzcf9 Qzd73 Qzcf0 Qz1865 Qza01 Qzc44 Qz1839 Qz1db Qz15ac Qzf Qzd.
Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.
Import finite_map.
Import string.
Import mlstring.
Import Qz19bf Qza14 Qze0d Qz45f Qz26.
Import Qz19c0 Qz1865 Qza0c Qz81e.
Import Qz1513 Qz7b0 Qz1866 Qz7b1.
Import Qza1 Qza2 Qz19c4.
Import Qz19c5 Qz145a Qzf0f Qz80b Qz819 Qzc45 Qz84d Qza01 Qz1bd Qz9b Qz96 Qz848 Qza12 Qz19bb Qz1839 Qzb Qz1d0 Qzc7 Qz7f8 Qz7f7 Qz7b2.
Import alignment.
Import Qz19c6 Qz15d7 Qz15d9 Qzd81.
Import Qz505 Qz19c4 Qz19c5.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc.
Import Qz7fd Qz802.
Import Qz12c Qz1bd.

Import Qz822 Qz7f2 Qz22.
Import Qz83a Qz819 Qz80b Qz82b.
Import Qz823.
Import Qz9a4 Qz839 Qz9a6 Qz7fb Qz7f1 Qz846 Qz545 Qzc4 Qz202.
Import Qz1cb.
Import Qz19c7 Qz9a7 Qzd7b Qz15cf Qz172d Qz89e Qz257 Qz9af Qz9fa Qz19c6 Qzc42 Qza0c Qza12 Qz84d Qz848 Qz351 Qz1d0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19c8 Qz1aa0 Qz1aa2 Qz1aa3 Qz1aa4 Qz1aa1.
Import Qz15ef Qz15ec Qz824 Qz825 Qz823 Qz82b Qz7f7 Qz1d6 Qz15e8 Qz15e7 Qz827.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1aa5 Qz1aa6 Qz834 Qze2a Qz50f.

Import Qz1aa7.

Import Qz1aa8 Qz144c Qz3ddb Qz96 Qz144d.
Theorem wd_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec ow:
mapped initial ->reached Qz15.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
top_state s hp owns bs ts arr old others ->(gas_cell s ts 32=panSem.Word ow /\gas_cell s ow 24=panSem.Word(n2w 0)) ->
evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others /\(gas_cell t ts 32=panSem.Word ow /\gas_cell t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co & Zero) Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).

set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++replace_arrays dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(row_header_fit s hp qt (proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_ & Bound).
rewrite <-Aqt in Zero|-*;unfold gas_cell in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import Qz40d2 Qz4043 Qz459 Qz248.
Theorem wd_union_zero {F}(initial x:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached Qz15.entry_call initial merge_program x ->top_state x hp owns bs ts arr old others ->
withdrawal_empty_outer x ->outer_entries x 0.
Proof.
intros M A0 T0 (ts' & ow & Ts' & (Dom & Ptr) & Zero).
pose proof T0 as(_ & _ & _ & _ & Ts & _);rewrite Ts in Ts';injection Ts' as <-.
assert(F0:gas_cell x ts 32=panSem.Word ow /\gas_cell x ow 24=panSem.Word(n2w 0))by auto.
apply wd_cap_zero;[exact(path_code _ _ (proj1 M) _ _ A0)|].
intros dest D0.
destruct(reached_outer_prefix _ _ _ _ D0 (path_code _ _ (proj1 M) _ _ A0) eq_refl)as(u1 & R1 & To1 & D1).
assert(V1:reached Qz15.entry_call initial (direct_union 24) x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32) ow
M V1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(reached_trans _ _ _ _ _ _ A0 To1)as A1.
destruct(reached_outer_prefix _ _ _ _ D1 (path_code _ _ (proj1 M) _ _ A1) eq_refl)as(u2 & R2 & To2 & D2).
assert(V2:reached Qz15.entry_call initial (direct_union 8) u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32) ow
M V2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(reached_trans _ _ _ _ _ _ A1 To2)as A2.
destruct(reached_outer_prefix _ _ _ _ D2 (path_code _ _ (proj1 M) _ _ A2) eq_refl)as(u3 & R3 & To3 & D3).
assert(V3:reached Qz15.entry_call initial (direct_union 40) u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8) ow
M V3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(reached_trans _ _ _ _ _ _ A2 To3)as A3.
destruct(reached_outer_prefix _ _ _ _ D3 (path_code _ _ (proj1 M) _ _ A3) eq_refl)as(u4 & R4 & To4 & D4).
assert(V4:reached Qz15.entry_call initial (direct_union 16) u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32) ow
M V4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(reached_trans _ _ _ _ _ _ A3 To4)as A4.
destruct(reached_outer_prefix _ _ _ _ D4 (path_code _ _ (proj1 M) _ _ A4) eq_refl)as(u5 & R5 & To5 & D5).
assert(V5:reached Qz15.entry_call initial (direct_union 48) u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(wd_union_step initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8) ow
M V5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
pose proof(reached_trans _ _ _ _ _ _ A4 To5)as A5.
destruct(reach_first _ _ _ _ D5)as[(_ & <-)|(p & u & E & Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(reached_domain _ _ _ _ (reached_trans _ _ _ _ _ _ To1 (reached_trans _ _ _ _ _ _ To2 (reached_trans _ _ _ _ _ _ To3 (reached_trans _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(excluded_reach _ _ (proj1 storage_decl_checks) _ _ _ _ (path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks) Rest)as Bad;discriminate Bad.
Qed.
End Qz40d3.

Module Qz40d4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f1 Qz795 Qz1d5 Qzf Qzd Qz1d0 Qz1dd Qz248 Qz7fa Qzb Qz1e3 Qz12c Qz459.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13ee Qz825 Qz1bd Qzd89 Qzc4 Qz509.
Import Qz144d Qz144c Qz7f7 Qz7b2 Qzc7 Qz505 Qz9c9.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz144e Qz1453 Qz848 Qz89e Qzd89 Qz819 Qz96 Qz2c1 Qzc7 Qz257.
Import Qz1480 Qz1481 Qz1482 Qz99 Qz1d1 Qz8b Qz147f Qz9f1 Qz7fa.
Import Qza0.
Import Qz3fb7 Qz1e Qzd7f Qz3fb6 Qz13fa Qza12 Qzd7b Qzf0f Qzd81 Qzc45 Qza0c Qz1c0.

Local Opaque guest_table evaluate.

Import Qz19c8 Qza01 Qz1839 Qzd78 Qzd79 Qzd81 Qzd71 Qzd69 Qzd08.
Import Qz40d1 Qz40d3 Qz4043 Qz4045 Qz15 Qz119 Qz2ef.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached Qz15.entry_call initial merge_program x ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->withdrawal_empty_outer x ->
work_at x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(withdrawal_top x bs pl rows n bo arr tx log builder Tables)as(hp & old & fresh & Top & _).
pose proof(wd_union_zero initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(direct_union_sites initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0 (path_mapped _ _ _ _ M A) ltac:(vm_compute;reflexivity) Sites Zero).
Qed.
End Qz40d4.

Module Qz40d5.
Import words.
Import lemmas.
Import asm.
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
Import Qzc4 Qz1bd Qz19f Qz829 Qz1dd Qz99 Qzb0 Qz96 Qza1 Qz505 Qz163 Qz827 Qz197 Qzb Qz12c Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7 Qza14 Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz9c9 Qz2c1 Qz351 Qz820 Qzd6c Qz3c6 Qz9b Qz9d Qzdeb Qz142d Qzdec Qz142e Qza12 Qz15fd Qzc42 Qzc45 Qz310 Qz342 Qz248 Qz30f Qz33f Qz281 Qz7a7 ProtectedGlobal Qz257 Qz466 Qz1bab Qz177c Qz1baa Qz177b Qz6f Qzeb Qz2ef Qz34e.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz3f8c Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fc8.
Import Qz3f6d Qz3fec Qz3fee Qz106 Qz3fef Qz29d Qz286 Qz3fea Qz3ff0 Qz3ff8 Qz3fbd Qz3ff9 Qz3ffa Qz3f6c Qz3f8d Qz2e34 Qz2b7 Qz748.
Open Scope N_scope.
Import Qz208 Qz102 Qz3ff9 Qz3ffb Qz3ffc Qz26d Qz209 Qz748 Qz1e3 Qzfc Qz780 Qz3f8c Qz6c2 Qz206 Qz15.
Import Qzb Qz171 Qz8e Qz1e Qz3f7e Qz3fce Qz3fca Qz281 Qz1bac Qzd6c Qz177b Qz177c Qz1baa ProtectedGlobal Qzf6 Qz6f Qzeb Qzec Qzed Qz116.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.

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
Import Qz827 Qz1d6 Qzd85 Qz82b Qza27 Qz1d1 Qz325e Qzc4 Qz96.

Import Qz1aa Qz145 Qz104 Qz119 Qz1c6 Qz125 Qz76 Qz171 Qz8e Qz334 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz400a Qz82b Qzd89 Qzdf6 Qzd85.
Theorem wd_destroy {F}(s:state 64 F) bo arr idx w addr:
mapped s ->withdrawal_tables s bo arr idx w ->has_word s(strlit "addr")addr ->
Qz119.work_at s (function_body guestFn_destroy_storage) 8000000000000.
Proof.
intros M W A.
destruct(withdrawal_tables_empty _ _ _ _ _ W)as(tx & tab & Ts & (_ & Slot) & Root).
apply(counted_destroy_work s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End Qz40d5.

Module Qz40d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qz40d5 Qz3fb7 Qz403f Qz40c8 Qz3bd6 Qz248 Qz1dd Qz1e3 Qz125c Qz119.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Definition wd_allow f:=in_list commit_family f &&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(excluded_entry destroy_mark wd_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=guest_table ->excludes_site destroy_mark wd_allow p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(excluded_reach _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem wd_commit {F}(s e:state 64 F)bo arr idx w addr val:
mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
reached commit s clear_storage e ->
Qz119.work_at e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(commit_destroy_address _ _ (proj1 M) Run)as(key & Key).
refine(wd_destroy e bo arr idx w key (path_mapped _ _ _ _ M Run) _ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Lft|(u & Write & Rest)]];[discriminate Bad|avoid_wd (proj1 M) Lft|].
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached (DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0) _ _ _ =>
destruct(step_call key0 sh0 f0 xs0 tail0 u destroy_mark clear_storage e ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Rest)
as[(body & ls & rt & Ent & At)|(pc & ls & sh & v & mid & (vs & Args & L & _) & Call & _ & _ & Tail)] end.
{ pose proof(Qz125c.entry_body _ _ _ _ _ _ (proj1 Mu) Ent)as E;change(body=function_body guestFn_acct_is_empty)in E;subst body;avoid_wd (proj1 Mu) At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
set(b:=set_var (strlit "e") v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad & _)|[Test|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ _ _ _ E Mb)) Done].
destruct(reached_step _ _ _ _ Test)as[(Bad & _)|(q & x & Edge & Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached (if ?cond then _ else _) _ _ _=>destruct cond;[|avoid_wd (proj1 Mb) Later] end.
destruct(discard_head _ _ _ _ _ Later)as[(Bad & _)|(body & ls1 & rt & Ent & At)];[discriminate Bad|].
pose proof(Qz125c.entry_body _ _ _ _ _ _ (proj1 Mb) Ent)as Eq;change(body=function_body guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad & _)|[First|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ (set_locals ls1(dec_clock b)) _ _ E Mb)) Done].
destruct(discard_head _ _ _ _ _ First)as[(Bad & _)|(bb & ls2 & rt2 & Ent2 & At2)];[discriminate Bad|].
destruct(destroy_binds (set_locals ls1(dec_clock b)) _ _ _ _ (proj1 Mb) Ent2)as(-> & _).
destruct(destroy_entry_only (set_locals ls2(dec_clock(set_locals ls1(dec_clock b)))) _ _ (proj1 Mb) At2 ltac:(vm_compute;reflexivity))as(_ & ->).
exact Up.
Qed.
End Qz40d6.

Module Qz40d7.
Import Qz12dc Qz1f84 Qzd77 Qz13fc.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz36fe Qz36fa Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Import Qz36f8.
Import Qz36fb Qz36fc.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36ff Qz40d6 Qz40c8 Qz403f Qz40c6 Qz403d Qz400a Qzdfe Qz2360 Qz30f Qz3bd6 Qz248 Qz125c Qz1e3 Qz119 Qz342.
Local Abbreviation getter:=(function_body guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F) addr:=
(forall en loaded value,reached credit_body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
forall x,reached credit_body s writer_commit x ->
exists en loaded value hp next,
reached credit_body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
has_word x(strlit "addr")addr /\has_word x(strlit "a")hp /\fresh_output loaded x hp next /\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in family_of credit_body.
Example wd_paths:
forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy wd_reach))(functions guestAst)=true /\
excludes_site destroy_mark(no_destroy wd_reach)credit_body=true /\
forallb(excluded_entry other_commit(in_list wd_reach))(functions guestAst)=true /\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->has_word s(strlit "addr")ca ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
wd_writer_ready s ca ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out
(reached_trans _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run (N.le_0_l _)). }
destruct wd_paths as(Cl & Cr & Sites & Root).
refine(cheap_through [strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qz125c.entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qz248.excluded_reach _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:Qz40c7.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr & aa & dd & ee & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh & Frame).
set(u:=set_locals ls0(dec_clock x))in *.
assert(A:has_word u(strlit "addr")ca /\has_word u(strlit "a")hp).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn [extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(path_code _ _ (proj1 M) _ _ Ac),wd_call in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(tables_across_journal_frame z x bo arr idx w hp top (proj1(Read g z val Visit E Arg Get)) H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply (N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(wd_commit u e bo arr idx w ca hp (path_mapped _ _ _ _ M At)
(tables_at_frame x u _ _ _ _ eq_refl After) Lo HiKey (proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End Qz40d7.

Module Qz40d8.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qzdfe Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.

Import Qz2360 Qz8e.
Import Qzb Qz96 Qz4c7 Qz40c6 Qz40c7 Qz1193 Qz1194.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qz163 Qz40c8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
(** * increment_nonce, create_ether, set_account_balance, set_code and
      clear_account_preserving_balance as members of the group *)
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in family_of commit++(strlit "modify_state_commit"::family_of(function_body guestFn_create_ether)).
Local Example commit_point_table:forallb(Qz248.excluded_entry writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & _ & In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1 & s1 & E & Later)];[apply changed_copy_refl|exfalso].
pose proof(Qz248.excluded_reach _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |-_=>exact(Qz125c.entry_body _ _ _ _ _ _(proj1 M)H) end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
Qed.
Lemma store_tail off W e T:off+W<=56 ->(forall F(s:state 64 F)w,amount_shaped s ->eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->
writer_tail T ->writer_tail(Seq(Store(field off)e)T).
Proof.
intros Fit Width Tail F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & Run & In)].
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
- pose proof(changed_store s m hp off e W Fit Room Ptr(fun w=>Width F s w Shape)Run)as C.
refine(changed_copy_trans hp s m u C(Tail F m u hp(mapped_preserved _ _ _ _ Run M)_ Room _ In)).
+ unfold has_word;rewrite(copy_pointer _ _ _ C);exact Ptr.
+ destruct Shape as(A & B & D);split;[|split];intros v V;[rewrite(copy_amount _ _ _ C)in V;exact(A v V)|rewrite(copy_hash _ _ _ C)in V;exact(B v V)|rewrite(copy_names _ _ _ C)in V;exact(D v V)].
Qed.
Lemma flat_width(v:panSem.v 64)sh:shape_of v=sh ->sh=One \/sh=Comb[One;One;One;One] ->8*N.of_nat(length(flatten v))<=match sh with One=>8|_=>32 end.
Proof.
intros E K;assert(L:N.of_nat(length(flatten v))=size_of_shape sh).
{ rewrite<-LENGTH_length,<-E;apply length_flatten_eq_size_of_shape;rewrite E;destruct K as[->| ->];reflexivity. }
rewrite L;destruct K as[->| ->];vm_compute;discriminate.
Qed.
Lemma balance_tail:writer_tail(Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish)).
Proof.
refine(store_tail 8 32 _ _ ltac:(lia)_ finish_tail);intros F s w(A & _)E.
exact(flat_width w _(A w E)(or_intror eq_refl)).
Qed.
Lemma nonce_tail:writer_tail(Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish)).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_ finish_tail);intros F s w _ E.
cbn[eval extra.OPT_MMAP]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end;try(injection E as <-;cbn;lia).
Qed.
Lemma hash_tail:writer_tail(Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish)).
Proof.
refine(store_tail 48 8 _ _ ltac:(lia)_ finish_tail);intros F s w(_ & A & _)E.
exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma cleared_tail:writer_tail(Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish))).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_(store_tail 48 8 _ _ ltac:(lia)_ finish_tail)).
- intros F s w _ E;cbn[eval]in E;injection E as <-;cbn;lia.
- intros F s w(_ & _ & A)E;exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma nb_store {F}(s t:state 64 F)hp v:w2n hp+56<=2952790016 ->has_word s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
evaluate(Store(field 8)(Var Local(strlit "nb")),s)=(None,t) ->changed_copy hp s t.
Proof.
intros Room Ptr Nb Sh Run;refine(changed_store s t hp 8 _ 32 ltac:(lia)Room Ptr _ Run).
intros w E;change(FLOOKUP(locals s)(strlit "nb")=Some w)in E;rewrite Nb in E;injection E as <-;exact(flat_width v _ Sh(or_intror eq_refl)).
Qed.
Lemma create_tail:writer_tail(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b & ls & rt & En & In)|(b & ls & rt & v & m & En & Run & Sh & _ & In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qz248.excluded_body _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(Qz248.excluded_reach _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in *.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2 & Run2 & I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E]. }
assert(Px:has_word x(strlit "a")hp)by(unfold has_word;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail F m2 u hp(mapped_preserved _ _ _ _ Run2 Mx)_ Room _ I2)).
+ unfold has_word;rewrite(copy_pointer _ _ _ C3);exact Ptr.
+ destruct Shape as(A1 & B1 & D1);split;[|split];intros w V;[rewrite(copy_amount _ _ _ C3)in V;exact(A1 w V)|rewrite(copy_hash _ _ _ C3)in V;exact(B1 w V)|rewrite(copy_names _ _ _ C3)in V;exact(D1 w V)].
Qed.
(** ** Every member of the group, at any entry after state_init *)
Definition nonce_rest:prog 64:=Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish).
Example nonce_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qz248.excludes_site destroy_mark(no_destroy account_reach)(writer_body nonce_rest)=true /\
forallb(Qz248.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qz248.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach (fun _=>false) nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:function_body guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.








Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qz248.excludes_site destroy_mark(no_destroy account_reach)(writer_body create_rest)=true /\
forallb(Qz248.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qz248.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example create_body:function_body guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qz248.excludes_site destroy_mark(no_destroy account_reach)(writer_body code_rest)=true /\
forallb(Qz248.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qz248.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy account_reach))(functions guestAst)=true /\
Qz248.excludes_site destroy_mark(no_destroy account_reach)(writer_body cleared_rest)=true /\
forallb(Qz248.excluded_entry other_commit(in_list account_reach))(functions guestAst)=true /\
Qz248.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz40d8.

Module Qz40d9.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qz1d1 Qzc58 Qz1e Qzb0 Qz2ef Qza8 Qza0 Qz1dd Qz1d0 Qz822 Qz1e3 Qz1a0 Qzdfe Qz1e2 Qzc7 Qz255 Qz9b.
Import Qzf.

Import Qz2360 Qz8e.
Import Qzb Qz96 Qz4c7 Qz40c6 Qz40c7 Qz1193 Qz1194.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qz163 Qz40c8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz40d8.
(** * The way to the commit without a premise on the shapes of the locals
    For the ends that store only values whose shape the end itself fixes, such as create_ether. *)
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation copy:=(copy_local_account(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition writer_tail_free(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->has_word s(strlit "a")hp ->w2n hp+56<=2952790016 ->
reached T s writer_commit u ->changed_copy hp s u.


Lemma finish_tail_free:writer_tail_free(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m & _ & In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1 & s1 & E & Later)];[apply changed_copy_refl|exfalso].
pose proof(Qz248.excluded_reach _ _ Qz40d8.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |-_=>exact(Qz125c.entry_body _ _ _ _ _ _(proj1 M)H) end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E].
Qed.
Lemma create_tail_free:writer_tail_free(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b & ls & rt & En & In)|(b & ls & rt & v & m & En & Run & Sh & _ & In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qz248.excluded_body _ _ Qz40d8.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(Qz248.excluded_reach _ _ Qz40d8.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs & _ & L & _);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=guest_table)by exact(proj1 M).
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in *.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2 & Run2 & I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1 & s1 & E & _)];[discriminate E|inversion E]. }
assert(Px:has_word x(strlit "a")hp)by(unfold has_word;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail_free F m2 u hp(mapped_preserved _ _ _ _ Run2 Mx)_ Room I2)).
unfold has_word;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail_free T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit_free {F}(s w:state 64 F)addr:
mapped s ->has_word s(strlit "addr")addr ->
(forall en loaded value,reached body s getter en ->state_frame en=state_frame s ->
has_word en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,heap_ptr_at loaded hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
has_word w(strlit "addr")addr /\has_word w(strlit "a")hp /\fresh_output loaded w hp next /\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,Qz1d0.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter /\has_word(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs & Args & Lookup & _);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
destruct(Qz2e9.unary_entry_value _ _ _ _ _ _ _ _ (proj1 Qz40c8.writer_callees) Lookup)as(x & E & Name & ->).
injection E as <-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b & ls & rt & En & In)|(b & ls & rt & value & loaded & En & ReadRun & Shape & Ret & AtCopy)].
{ destruct(Arg _ _ _ En)as(-> & _);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> & AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp & Heap & Align & Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var (strlit "a") value (set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var (strlit "a") value (set_locals(locals s)loaded))in *.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied & Copy & Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(local_account_copy_globals before copied (strlit "a")hp Mb Heap Align Cap Copy)as(Ptr & Fit & NamesCopy & Frame & HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy (seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n heap_limit)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:has_word w(strlit "addr")addr).
{ unfold has_word;rewrite La,(framed_sound (strlit "addr") copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:has_word w(strlit "a")hp)by(unfold has_word;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(heap_next hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn [set_locals dec_clock globals memory].
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+ exact High.
- constructor.
+ exact OldPtr.
+ change(heap_ptr_at w (heap_next hp(n2w 56)));unfold heap_ptr_at;rewrite Names;exact Next.
+ exact Al.
+ exact Span.
+ change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+ change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+ exact(eq_trans Dm Domain).
+ exact(eq_trans By Byte).
+ intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
(** create_ether *)
Definition create_to_commit {F}:=@writer_to_commit_free create_rest create_tail_free F.
End Qz40d9.

Module Qz40da.
Import Qz12dc Qz1f84 Qzd77 Qz13fc.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz36fe Qz36fa Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Import Qz36f8.
Import Qz36fb Qz36fc.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36ff Qz40d6 Qz40c8 Qz403f Qz40c6 Qz403d Qz400a Qzdfe Qz2360 Qz30f Qz3bd6 Qz248 Qz125c Qz1e3 Qz119 Qz342.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz40d7 Qz40d9.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->has_word s(strlit "addr")ca ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(create_to_commit s x ca M Akey Pos R).
Qed.
End Qz40da.

Module Qz40db.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz36fe Qz36fa Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36ff Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Import Qz36f8.
Import Qz36fb Qz36fc.
Import Qz40da Qz403f Qz1d0.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
Qz1d0.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")] credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P (vs & Args & L & Tick).
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch goal with |- cheap_destroys _ ?e=>set(en:=e)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path (complete_tables_at_frame_layout s en _ _ _ _ eq_refl State) Order Begin End eq_refl U P).
Qed.
End Qz40db.

Module Qz40dc.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz36fe Qz36fa Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36ff Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Import Qz36f8.
Import Qz36fb Qz36fc.
Import Qz40da Qz403f Qz1d0.
Import Qz40db Qz1029 Qz1033 Qz102a Qz505 Qz125c.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,
Qz1d0.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")] credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Run))as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site))as C.
destruct(Qz1033.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad & _)|(raw & V & B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(Qz1033.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad & _)|(amt & _ & B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?entry_state _ _=>set(b:=entry_state)in * end.
destruct(Qz102a.lreach_deccall _ _ _ _ _ _ _ _ B2)as[(Bad & _)|(pc & ls & rt & val & mid & (vs & Args & Look & _) & Get & _ & Tail)];[discriminate Bad|].
assert(Cb:code b=guest_table)by exact C.
rewrite Cb in Look;pose proof(arithmetic_reader_sound 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look (set_locals ls(dec_clock b)) mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(Qz102a.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Left|(last & _ & Right)]];[discriminate Bad| |pose proof(Qz125c.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qz102a.lreach_plain2 _ _ _ _ _ _ Left)as(_ & ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with |- withdrawal_complete_tables_layout ?g _ _ _ _ =>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte (complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold has_word,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz40dc.

Module Qz40dd.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz36fe Qz36fa Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz36ff Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Import Qz36f8.
Import Qz36fb Qz36fc.
Import Qz40da Qz403f Qz1d0.
Import Qz40db Qz1029 Qz1033 Qz102a Qz505 Qz125c.
Import Qz40dc Qz3700 Qz4044.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
lreach (While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached output_init out (While withdrawal_guard withdrawal_iteration)x /\
withdrawal_complete_tables_layout x bo arr idx w /\has_word x(strlit "wd")rows /\has_word x(strlit "nwd")(n2w n) /\exists j,has_word x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag (Site & W & Rows & Nw & j & Iw & Bound) G Nz Tick Body [->| ->].
2:{ pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n 0 D Out Here ((complete_tables_at_frame_layout) s (dec_clock s) bo arr idx w eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(lreach_while_ck _ _ _ I _ _ Base Step Run)as[(Bad & _)|(s & flag & (Site & W & Rows & Nw & j & Iw & Bound) & G & Nz & Tick & Lex)];[discriminate Bad|].
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out (dec_clock s)t bo arr idx w rows j n D Out Here (complete_tables_at_frame_layout s (dec_clock s) bo arr idx w eq_refl W) Order Lo Size Live Rows Iw U P Lex).
Qed.
End Qz40dd.

Module Qz40de.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qz2c1.
Import Qzd39.
Import Qzd71.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import Qz9f8 Qzaff.
Import ffi.


Import Qz17ec.
Import Qzd6e.
Import Qz14bb.

Import Qz1532.

Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a.
Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.

Import Qz1f99.


Import Qz1f9b Qz18d0 Qz1519 Qz1517 Qz1f92 Qz1455.
Import Qz1f9c Qz1f93 Qzaff Qz15af Qz1f9d.
Import Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz2ef Qz30c Qza14 Qza16 Qzd39 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9.
Import Qz1865 Qz1839 Qzd7b Qz1448 Qz1459 Qz3c6.
Import Qz1306 Qzd Qz257 Qzb Qz150d Qz45e Qzd35 Qz1e Qz1dd Qz9ab Qz1d0 Qzf Qz9ca Qzd14 Qzc7.
Import Qzd8a Qzd89 Qza12 Qz819 Qzd75 Qz145a Qzd7f Qz89e Qz84d Qzc45 Qz1bd Qzdee Qzd6c Qzd71 Qz12c Qz96 Qz2be Qzd77 Qz15 Qz1e3.
Import Qz130e Qzc46 Qz1f5c Qz1f58 Qz30f0 Qz1866 Qza0c Qz1a0 Qz7ca Qz848 Qzd16 Qz847.
Import Qz8a6 Qz222d Qz248 Qz9af Qzc42 Qz1cd5 Qz20f7 Qzd79 Qzd78 Qz8a5 Qz9b Qz9c3 Qz30f1 Qz30ef Qz1857 Qz432 Qz30a Qz3174 Qz150b Qz19be Qz1fdd Qz36ee Qzeba Qz9b0.
Import HostMemory.
Import Qz36eb Qz36ef Qz36ec.

Import Qz1564 Qz1583 Qz14ff Qz1f9b.
Import Qz36f7 Qz36f8 Qz3700 Qz116e Qze6a Qze6d Qzdff.


Import Qz3701 Qz3fb7.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import Qz40c9 Qz40dd Qz40dc Qz1029 Qz1033 Qz102a Qz125c Qz116e Qz1f91.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
reached Qz15.entry_call start withdrawal_stmt u ->reached withdrawal_stmt u wb s ->
state_frame s=state_frame u ->has_word s(strlit "pl")pl ->prior_withdrawal_catalog u bo arr pl rows n bs cell ->linked_block_index u bs ->
lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Csx:code s=guest_table)by exact(path_code _ _ (proj1 Mu) _ _ AtBody).
rewrite wb_shape in Way.
destruct(Qz102a.lreach_seq _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|apply Qz102a.lreach_plain2 in In as(Bad & _);discriminate Bad|].
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(fresh_passive_withdrawal_state start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(Qz1033.lreach_dec _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(Qz1033.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(Qz1033.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in * end.
destruct(Qz102a.lreach_seq _ _ _ _ _ Rest3)as[(E & _)|[In|(last & _ & Later)]];[discriminate E| |pose proof(Qz125c.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s (While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1 (dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2 (dec_run (strlit "i") One (panLang.Const(n2w 0)) _ (set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0)) eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:linked_withdrawal b w).
{ apply(block_index_frame mid b (w_bs w) eq_refl);rewrite<-Eq.
apply(linked_across_fresh s mid bs base mid_heap ltac:(lia) ltac:(rewrite Eq,Ts;lia) H Hm ltac:(rewrite Ts;lia) Dom Byte (fun a L E=>Older a ltac:(lia) ltac:(lia)));exact(block_index_frame u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows (w2n n) D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb LinkM) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) In).
Qed.
End Qz40de.

Module Qz40df.
Import Qz10c8.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz422 Qz11 Qz7ba Qz1b8 Qzfe Qzc7 Qz2c0 Qz19d Qz3d4.
Import Qz3d8 Qz402.
Import Parameters.

Import Qz3fe Qz109a Qz3fc Qz22 Qz3d8 Qz402.
Import Qz109b Qz109c Qz1f.
Import Qz8a Qz109f Qz109e Qz7b8 Qz5f2.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz10a0 Qz5cd Qz8e Qzc7 Qz99 Qzc4.
Import ast.
Import Qz1a0 Qz10a1 Qz67b Qzb39 Qz9b Qz679 Qz647 Qz424 Qz428 Qz3c6 Qz11 Qza1 Qz89a.
Import Qz10a2 Qz506 Qz257 Qz45d.
Import Qz10a3 Qz355.
Import Qz10a4 Qz10cb.

Import Qz10cc Qz381a Qz381c Qz3813 Qz3819 Qz3816.


Import Qz381d Qz3812 Qz3811 Qz400c Qzc7.


Import Qz1029 Qz1d0 Qzb0 Qz10cb Qz10cc.


Import Qz310 Qz248 Qz1be5 Qz40c9 Qz1f91.
Local Abbreviation enc:=(function_body guestFn_process_withdrawals).
Local Abbreviation bl:=(function_body guestFn_create_ether).
Definition wc_root(p:prog 64):bool:=match p with
| DecCall a _ f [Var Local k] (Seq (panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add")
| _=>false end.
Definition wc_name(f:funname):=bool_decide(f=strlit "create_ether").
Definition wc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>wc_name f|_=>false end.
Definition wc_allow f:=below_inc f.
Example wc_checks:
forallb(declaration_origin wc_root wc_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent wc_root (fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent wc_root (fun _=>false))(fun _=>true)enc=true /\
forallb(excluded_entry wc_call wc_allow)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)wc_allow)(functions guestAst)=true /\
excludes_site(fun _=>false)wc_allow enc=true /\
List.filter wc_call (Qz125c.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem wd_credit_origin {F}(s t:state 64 F):
code s=guest_table ->reached enc s bl t ->
exists u ls rt,lreach enc s withdraw_credit_call u /\
Qz1d0.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")] bl ls rt /\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D & P & Top & T & Fm & H & Only).
destruct(reached_incoming wc_root (fun _=>false)wc_name D P enc s t bl C Top eq_refl At eq_refl)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold wc_name in N;apply bool_decide_spec in N;subst f.
assert(Mk:wc_call p=true)by(destruct p;try contradiction;destruct Here as(-> & _);reflexivity).
pose proof(reached_mark_is_lexical wc_call wc_allow enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter wc_call (Qz125c.subs enc)))by(apply List.filter_In;split;[exact(Qz125c.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_ & <-).
exists u,ls,rt;auto.
Qed.
End Qz40df.

Module Qz40e0.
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
Import Qz3f75 Qz3fa7 Qz3fcf Qz3fd0 Qz3fcc Qz3fd2 Qz3fd3 Qz3fd4 Qz3fd5 Qz3fe1 Qz3fe2 Qz3fe3 Qz3fe4.
Import Qz3fe5 Qz403d Qz403f Qz1d0 Qz1e Qzf Qzd Qz1e3 Qz119.
Open Scope N_scope.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",heap_destroy_price)].
Definition wd_cost P (p:prog 64):option N:=option_map Qz3fa7.rc (Qz3fd3.cost (Qz3fa7.known (upper_map P) sharp_rows) sharp_loops 40 p []).


Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root (start:state 64 F) P p n:
List.Forall (given_on root start) P ->wd_cost P p=Some n -> reached_budget root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qz3fd3.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as <-|discriminate Q].
exact(Qz3fd3.reached_body root start sharp_low sharp_loops low_env sharp_loops_ok sharp_rows _ 40 _ o (sharp_rows_ok F) (upper_env _ _ _ G) C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):
mapped s ->cheap_destroys credit_body s ->work_at s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall (given_on credit_body s) wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as <- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k (reached_root _ _) M).
Qed.
End Qz40e0.

Module Qz40e1.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qz2c1.
Import Qzd39.
Import Qzd71.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import Qz9f8 Qzaff.
Import ffi.


Import Qz17ec.
Import Qzd6e.
Import Qz14bb.

Import Qz1532.

Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a.
Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98 Qz1029 Qz3e77.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.

Import Qz1f99.


Import Qz1f9b Qz18d0 Qz1519 Qz1517 Qz1f92 Qz1455.
Import Qz1f9c Qz1f93 Qzaff Qz15af Qz1f9d.
Import Qz1751 Qzd5b Qz1752 Qzd37 Qz208 Qz1e2 Qz953 Qz2ef Qz30c Qza14 Qza16 Qzd39 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9.
Import Qz1865 Qz1839 Qzd7b Qz1448 Qz1459 Qz3c6.
Import Qz1306 Qzd Qz257 Qzb Qz150d Qz45e Qzd35 Qz1e Qz1dd Qz9ab Qz1d0 Qzf Qz9ca Qzd14 Qzc7.
Import Qzd8a Qzd89 Qza12 Qz819 Qzd75 Qz145a Qzd7f Qz89e Qz84d Qzc45 Qz1bd Qzdee Qzd6c Qzd71 Qz12c Qz96 Qz2be Qzd77 Qz15 Qz1e3.
Import Qz130e Qzc46 Qz1f5c Qz1f58 Qz30f0 Qz1866 Qza0c Qz1a0 Qz7ca Qz848 Qzd16 Qz847.
Import Qz8a6 Qz222d Qz248 Qz9af Qzc42 Qz1cd5 Qz20f7 Qzd79 Qzd78 Qz8a5 Qz9b Qz9c3 Qz30f1 Qz30ef Qz1857 Qz432 Qz30a Qz3174 Qz150b Qz19be Qz1fdd Qz36ee Qzeba Qz9b0.
Import HostMemory.
Import Qz36eb Qz36ef Qz36ec.

Import Qz1564 Qz1583 Qz14ff Qz1f9b.
Import Qz36f7 Qz36f8 Qz3700 Qz116e Qze6a Qze6d Qzdff.


Import Qz3701 Qz3fb7.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import Qz3ed6 Qz3e78 Qz37db Qz40c9 Qz40cb Qz3fc7 Qz1481 Qz40cc Qz1e3 Qz3fb9 Qz32e0 Qz7b0 Qz7b1 Qz9f1 Qzd7f Qzd37 Qz3eca Qz30f Qz1480 Qz7fa Qz144c Qz3e8d Qz1455.
Local Opaque evaluate.
Import Qz150d Qz1e Qz2ef.
Theorem wd_shifted input ctxt s0 k high u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start high ->saved_pair_words Qz15.entry_call start high ->
payment_seeds start high ->later_transaction_returns start(high+1) ->
reached Qz15.entry_call start wb u ->high+1<=clock u ->
exists bo arr pl rows n bs cell,has_word u(strlit "pl")pl /\prior_withdrawal_catalog u bo arr pl rows n bs cell /\linked_block_index u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(block_call_site start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(history_crossed_at bb (strlit "process_withdrawals") withdrawal_stmt caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ R1))as T5.
destruct(history_done_at input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(later_counted input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")withdrawal_stmt caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.

pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(prior_withdrawal_catalog_frame caller (set_locals ls(dec_clock caller)) bo arr pl rows n bs cell Ms eq_refl Cu)|exact(block_index_frame caller (set_locals ls(dec_clock caller)) bs eq_refl Link)]].
unfold calls_here in Site;cbn in Site;destruct Site as(_ & <-).
destruct Enter as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pls;rewrite Pls in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
Qed.
End Qz40e1.

Module Qz40e2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Definition before_destroy (f:mlstring):bool:=negb(named (List.map strlit ["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"]) f).
Import Qz206 Qz403d Qz400a.
Definition top_targets:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(through_entry top_targets destroy_mark before_destroy)(functions guestAst)=true /\
excludes_site destroy_mark before_destroy Qz15.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Definition inside_round (start e:S):=exists h,reached Qz15.entry_call start frame_iteration h /\reached frame_iteration h clear_storage e.
Definition outside_price (start:S) p (s:S):=forall e,reached p s clear_storage e ->
inside_round start e \/Qz119.work_at e counted_destroy_body heap_destroy_price.
Definition outside_body (start:S) p:=forall s,reached Qz15.entry_call start p s ->outside_price start p s.
Definition cheap_outside (start:S):=outside_price start Qz15.entry_call start.
Theorem outside_split start:mapped start ->
outside_body start(function_body guestFn_process_transaction) ->
outside_body start(function_body guestFn_process_unchecked_system_transaction) ->
(forall s,reached Qz15.entry_call start wb s ->cheap_destroys wb s) ->
cheap_outside start.
Proof.
intros M Tx Sys Wd e Path.
destruct(through_calls top_targets destroy_mark before_destroy (proj1 top_paths) _ _ _ _ (proj1 M) (proj2 top_paths) Path ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(Qz12dc.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold top_targets,named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(Qz3e8d.named_body x _ args b ls rt (function_body guestFn_process_transaction) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(Qz3e8d.named_body x _ args b ls rt (function_body guestFn_process_unchecked_system_transaction) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(Qz3e8d.named_body x _ args b ls rt (function_body guestFn_process_withdrawals) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End Qz40e2.

Module Qz40e3.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Definition wd_targets:=[strlit "create_ether"].
Definition wd_only (f:mlstring):bool:=named (List.map strlit ["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]) f.
Example wd_paths:forallb(through_entry wd_targets destroy_mark wd_only)(functions guestAst)=true /\
excludes_site destroy_mark wd_only wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem withdrawal_destroy_price:covered_starts(fun _ _ s0 k=>forall sys,reached Qz15.entry_call(set_clock k s0) wb sys ->
cheap_destroys wb sys).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k ((D & Un) & Facts & Meter & Runs & _) sys Root.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts (N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0 (N.le_0_l _) U1 P1)as(Txs & _).
pose proof(more_reached 2 _ _ _ _ Root)as R.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.

destruct(wd_shifted input ctxt s0 (k+2) (0+1) _ D U1 P1 Seeds Txs R (N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold start_facts in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct withdraw_once as(Once & Lex & Mark & Shape).
destruct(block_call_site _ sys _ _ _ Once Lex Mark (proj1 M0) Root)as(bb & caller & args & ls & rt & Rb & At & Site & Enter & Eq).
rewrite Shape in At,Site.
assert(Rs:reached Qz15.entry_call (set_clock k s0) withdrawal_stmt caller)by exact(reached_trans _ _ _ _ _ _ Rb(lreach_reached _ _ _ _ At)).
assert(Body:reached withdrawal_stmt caller wb sys).
{ rewrite Eq;unfold calls_here in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:state_frame sys=state_frame caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(more_clock 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:state_frame caller=state_frame(more_clock 2 sys))by exact(eq_sym Frame).
refine(cheap_through wd_targets wd_only wb sys (proj1 wd_paths)(proj2 wd_paths) C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold wd_targets,named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Ac))as Mx.
pose proof(Qz3e8d.named_body x _ args1 b ls1 rt1 (function_body guestFn_create_ether) Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(Qz12dc.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in *.
destruct(wd_credit_origin sys st C Path)as(en & locals & ret & L & Ent & Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl
(prior_withdrawal_catalog_frame _ _ _ _ _ _ _ _ _ Ms Back Prior)
(block_index_frame _ _ _ Back Link) L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End Qz40e3.

Module Qz40e4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Import Qz206 Qz207 Qz403d Qz400a Qz40e2 Qz40e3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Lemma driver_path (start s:S) p u:
reached Qz15.entry_call start driver s ->reached driver s p u ->
p=driver \/p=Seq frame_loop stop \/p=frame_loop \/p=stop \/
exists h,reached Qz15.entry_call start frame_iteration h /\reached frame_iteration h p u.
Proof.
intros Root Path;induction Path as[|q t p u Before IH Child];[now left|].
destruct IH as[->|[->|[->|[->|(h & At & Way)]]]].
- change(child_run (Dec (strlit "go") One (Const(n2w 1)) (Seq frame_loop stop)) t p u) in Child.
inversion Child;subst;right;left;reflexivity.
- inversion Child;subst;[right;right;left|right;right;right;left];reflexivity.
- unfold frame_loop in Child;inversion Child;subst.
+ right;right;right;right;exists(dec_clock t);split;[exact(reached_trans _ _ _ _ _ _ Root(reached_child _ _ _ _ _ _ Before Child))|apply reached_root].
+ right;right;left;reflexivity.
- inversion Child.
- right;right;right;right;exists h;exact(conj At(reached_child _ _ _ _ _ _ Way Child)).
Qed.
Lemma outside_driver start:outside_body start driver.
Proof.
intros s Root e Way;left;destruct(driver_path start s _ _ Root Way)as[E|[E|[E|[E|J]]]];try discriminate E;exact J.
Qed.
Theorem outside_covered:
covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_process_transaction)) ->
covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_process_unchecked_system_transaction)) ->
covered_starts(fun _ _ s0 k=>cheap_outside(set_clock k s0)).
Proof.
intros Tx Sys;refine(covered_map _ _ _ (covered_both _ _ covered_facts
(covered_both _ _ Tx (covered_both _ _ Sys (withdrawal_destroy_price covered_facts covered_histories))))).
intros input ctxt s0 k ((M & _) & T & S0 & W);exact(outside_split _ M T S0 W).
Qed.
End Qz40e4.

Module Qz40e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qzee0 Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz375 Qz15d Qza1 Qz8e Qz202 Qzb04 Qz1e Qz12c Qzb03 Qz2d4 Qz2d2 Qza0.
Import lemmas.
Import SourceSemantics.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d4 Qz190.
Import Qz2d0.
Import Base.
Import Parameters.
Import panSem.
Import Qz469 Qz2d4 Qzd Qz248 Qz342 Qz310 Qz45a Qz459 Qz462 Qz1e Qz2c4 Qz464 Qz7ca Qz7cd Qza0 Qza1 Qz1dd Qz30f Qz1d0 Qz33f Qz312 Qz7ad Qzf Qz15 Qz45c Qzaf.

Import Qzee1 Qz375 Qz2dba Qz3c0a Qz351 Qz50a Qz787 Qz37b Qz96 Qz2c6 Qzb Qzc4 Qz8a.
Import panLang.
Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition startup_name (f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark (p:prog 64) :=
match p with Dec k _ _ (Dec d _ _ (Seq(Call _ f _) _)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := discard_named(strlit "frame_start")p.
Local Definition startup_tail_mark p := at_start_tail p || child_start_tail_mark p.
Local Example startup_origins_checked:
origins_checked startup_body_mark no_origin startup_name /\
origins_checked startup_call_mark startup_tail_mark no_origin /\
excludes_site(disallowed_parent startup_body_mark no_origin)(fun _=>true)Qz15.entry_call=true /\
excludes_site(disallowed_parent startup_call_mark startup_tail_mark)(fun _=>true)Qz15.entry_call=true /\
startup_body_mark Qz15.entry_call=false /\startup_call_mark Qz15.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.
Local Example only_startup_call:
List.forallb startup_call_mark(guest_sites invokes_startup Qz15.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark start_body=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:
child_start_tail_mark p=true ->p=Qz2d4.start_frame_call.
Proof.
unfold child_start_tail_mark;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply discard_named_exact in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Definition prologue_name (f:funname) := bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark (p:prog 64) :=
match p with Seq _ (Dec k _ _ (Seq (If _ (Dec v _ _ _) _) _)) =>
bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v")
| _=>false end.
Local Definition invokes_prologue (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>prologue_name f |_=>false end.
Local Definition prologue_call:prog 64:=match start_body with Dec _ _ _ (Dec _ _ _ (Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:
origins_checked prologue_mark no_origin prologue_name /\
excludes_site(disallowed_parent prologue_mark no_origin)(fun _=>true)Qz15.entry_call=true /\
prologue_mark Qz15.entry_call=false /\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:guest_sites invokes_prologue Qz15.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:
unique_route [declaration_tail;declaration_tail;seq_first] invokes_prologue start_body prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Theorem frame_start_caller_reached {F}(start entry:state 64 F):
code start=guest_table ->reached Qz15.entry_call start start_body entry ->
exists caller, state_frame entry=state_frame caller /\clock entry+1<=clock caller /\
(reached Qz15.entry_call start process_launch_tail caller \/
(reached Qz15.entry_call start Qz2d4.start_frame_call caller /\reached Qz2d4.start_frame_call caller start_body entry)).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs & _ & _ & Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply discard_named_exact in Exact.
change(p=start_call)in Exact;subst p.
destruct(reached_incoming _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply start_tail_exact in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call driver_tail)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qz2d4.start_frame_call in InTail.
inversion InTail;subst;split;[exact Path|].
eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge].
Qed.

Import Qz50f.
Theorem prologue_start_reached {F}(start en:state 64 F):
code start=guest_table ->reached Qz15.entry_call start prologue en ->
exists entry,reached Qz15.entry_call start start_body entry /\
state_frame en=state_frame entry /\clock en+1<=clock entry /\reached start_body entry prologue en.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0 & P0) & E0 & Off0 & Mk).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)
as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ _ _ prologue_route_checked Code At)as(entry & Origin & Follow).
assert(Same:state_frame s=state_frame entry /\clock s=clock entry).
{ destruct Follow as(b1 & u1 & B1 & R1 & b2 & u2 & B2 & R2 & b3 & u3 & B3 & R3 & _ & <-).
cbn in B1;injection B1 as <-;cbn in B2;injection B2 as <-;cbn in B3;injection B3 as <-.
cbn[function_body guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs & _ & _ & Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
split;[rewrite <-(proj2 Same);change(clock s-1+1<=clock s);lia|].
exact(reached_child _ _ _ _ _ _ (route_reaches _ _ _ _ _ Follow) Edge).
Qed.
End Qz40e5.

Module Qz40e6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Import Qz206 Qz207 Qz403d Qz400a Qz40e2 Qz40e3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qz2d4 Qz40e4.
Definition child_cut(p:prog 64):bool:=match p with
| Seq (panLang.Call(Some(None,None)) f [])(panLang.Return(Const _))=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition before_child (f:mlstring):bool:=negb(named (List.map strlit ["generic_call";"generic_create";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"start_child"]) f).
Example child_paths:forallb(through_entry [strlit "run_frames"] child_cut before_child)(functions guestAst)=true /\
excludes_site child_cut before_child Qz15.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma child_price (start s:S):mapped start ->
reached Qz15.entry_call start start_frame_call s ->
outside_price start start_frame_call s.
Proof.
intros M R e At.
destruct(through_calls _ _ _ (proj1 child_paths) _ _ _ _ (proj1 M) (proj2 child_paths) R ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(Qz3e8d.named_body x _ args b ls rt driver (path_mapped _ _ _ _ M Ac) En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(outside_driver start _ (Qz12dc.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En) e (reached_trans _ _ _ _ _ _ Inside At)).
Qed.
End Qz40e6.

Module Qz40e7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Import Qz206 Qz207 Qz403d Qz400a Qz40e2 Qz40e3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Qz1c9f Qz125c Qz40e4.
Definition harmless f:=before_destroy f && negb(named (List.map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"verify_stateless_new_payload"]) f).
Lemma harmless_closed:forallb(excluded_entry destroy_mark harmless)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition routes p names:=forallb(fun q=>negb(destroy_mark q))(Qz125c.subs p) &&
forallb(fun f=>harmless f ||named names f)(Qz125c.callees p).
Local Opaque harmless destroy_mark.
Definition route_price (start:S) p (s:S) f:=forall q x args b ls rt,
lreach p s q x ->calls_here q f args ->Qz1d0.entry_call x f args b ls rt ->
outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:destroy_mark clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names: mapped s ->routes p names=true ->
(forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(first_called_scope _ _ _ _ Visit)as[L|(q & x & f & args & b & ls & rt & L & H & E & Rest)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(excluded_body _ _ harmless_closed x f args b ls rt C E A)as Ex.
pose proof(excluded_reach _ _ harmless_closed b (set_locals ls(dec_clock x)) _ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached Qz15.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:
mapped start ->reached Qz15.entry_call start p s ->
(exists ps sh,FLOOKUP guest_table f=Some(ps,(b,sh))) ->
outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(lreach_reached _ _ _ _ L))as A.
pose proof(Qz3e8d.named_body x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _ (Qz12dc.entry_reached _ _ _ _ _ _ _ _ _ A H E)).
Qed.




Lemma route_frame_prologue start:mapped start ->
outside_writer start(function_body guestFn_frame_prologue)(strlit "move_ether") ->
outside_body start(function_body guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_prologue) s [strlit "move_ether"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->
outside_body start(function_body guestFn_frame_prologue) ->
outside_body start(function_body guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_frame_start) s [strlit "frame_prologue"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "frame_prologue") (function_body guestFn_frame_prologue) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
Lemma route_process_message start:mapped start ->
outside_body start(function_body guestFn_frame_start) ->
outside_body start(function_body guestFn_depth0_prepare) ->
outside_body start(function_body guestFn_process_message).
Proof.
intros M H1 H2 s R.
refine(outside_routes start (function_body guestFn_process_message) s [strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "run_frames") (function_body guestFn_run_frames) M R ltac:(vm_compute;do 2 eexists;reflexivity) (outside_driver start)).
- exact(delegate_body _ _ _ (strlit "frame_start") (function_body guestFn_frame_start) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(delegate_body _ _ _ (strlit "depth0_prepare") (function_body guestFn_depth0_prepare) M R ltac:(vm_compute;do 2 eexists;reflexivity) H2).
Qed.
Lemma route_process_create_message start:mapped start ->
outside_writer start(function_body guestFn_process_create_message)(strlit "create_finish") ->
outside_body start(function_body guestFn_process_message) ->
outside_writer start(function_body guestFn_process_create_message)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_create_message)(strlit "destroy_storage") ->
outside_body start(function_body guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start (function_body guestFn_process_create_message) s [strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->
outside_body start(function_body guestFn_process_create_message) ->
outside_body start(function_body guestFn_process_message) ->
outside_body start(function_body guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start (function_body guestFn_process_message_call) s [strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_create_message") (function_body guestFn_process_create_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
- exact(delegate_body _ _ _ (strlit "process_message") (function_body guestFn_process_message) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
Qed.
Lemma route_process_transaction start:mapped start ->
outside_writer start(function_body guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->
outside_body start(function_body guestFn_process_message_call) ->
outside_writer start(function_body guestFn_process_transaction)(strlit "increment_nonce") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "create_ether") ->
outside_writer start(function_body guestFn_process_transaction)(strlit "set_account_balance") ->
outside_body start(function_body guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start (function_body guestFn_process_transaction) s [strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | | discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->
outside_body start(function_body guestFn_process_message_call) ->
outside_body start(function_body guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start (function_body guestFn_process_unchecked_system_transaction) s [strlit "process_message_call"] (path_mapped _ _ _ _ M R) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ | discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _ (strlit "process_message_call") (function_body guestFn_process_message_call) M R ltac:(vm_compute;do 2 eexists;reflexivity) H0).
Qed.
End Qz40e7.

Module Qz40e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz15 Qz3ba Qz869 Qz33f Qz34e Qz310 Qz86a Qz1dd Qz30f Qz342 Qz248 Qz2e4 Qz2c4 Qz1e2 Qz86f.
Import Qza1 Qz870.
Local Opaque evaluate guest_table guestAst.
Lemma depth_snapshot_memory {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->memory_globals t=memory_globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem preparation_origin {F}(start en:state 64 F):code start=guest_table ->
reached Qz15.entry_call start depth_prepare en ->exists prep,reached Qz15.entry_call start preparation prep /\reached preparation prep depth_prepare en /\memory_globals en=memory_globals prep.
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
exists u8;split;[exact P8|];split.
- eapply reached_child;[|exact Edge].
eapply reached_child;[|exact X5].
eapply reached_child;[|exact X6].
eapply reached_child;[|exact X7].
eapply reached_child;[apply reached_root|exact X8].
- change(memory_globals s=memory_globals u8).
assert(G5:memory_globals s=memory_globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:memory_globals u5=memory_globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:memory_globals u6=memory_globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(depth_snapshot_memory _ _ _ H)end. }
assert(G8:memory_globals u7=memory_globals u8)by(inversion X8;subst;reflexivity).
now rewrite G5,G6,G7,G8.
Qed.
End Qz40e8.

Module Qz40e9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Import Qz206 Qz207 Qz403d Qz400a Qz40e2 Qz40e3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Qz1c9f Qz125c Qz40e4.
Import Qzd85 Qzb Qz40e7 Qz40e8 Qz2c4 Qz3ba Qz85c Qz3c37 Qz3192.
Definition storage_name(f:funname):=bool_decide(f=strlit "destroy_storage").
Lemma storage_origins:forallb(declaration_origin destroy_mark storage_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent destroy_mark (fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent destroy_mark (fun _=>false))(fun _=>true)Qz15.entry_call=true /\
destroy_mark Qz15.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_destroy_empty (start e:S):mapped start ->
reached Qz15.entry_call start clear_storage e ->
empty_transaction_storage e ->Qz119.work_at e counted_destroy_body heap_destroy_price.
Proof.
intros M R (tx & tab & Ts & (_ & Slot) & Root).
destruct storage_origins as(D & P & Top & Off).
destruct(reached_incoming destroy_mark (fun _=>false)storage_name D P Qz15.entry_call start e clear_storage (proj1 M) Top Off R destroy_matches)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold storage_name in N;apply bool_decide_spec in N;subst f.
destruct(destroy_binds u _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) En)as(_ & a & A).
refine(counted_destroy_work e inner_limit(path_mapped _ _ _ _ M R) _ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _ (or_introl Root))));rewrite E;exact A.
Qed.
Theorem covered_writer_one:covered_starts(fun _ _ s0 k=>ready_timed_writer_sites(set_clock k s0)1).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)covered_histories)).
intros input ctxt s0 k ((D & Facts) & Meter & _).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).
destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & _).
exact(proj2(writers_from_residuals input ctxt s0 k 0 D U1 P1 Res (fun _=>conj Sys Tx))(N.le_0_l _)).
Qed.
Theorem covered_depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0) depth_prepare).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (covered_more 1 _ covered_writer_one))).
intros input ctxt s0 k ((M & _) & Writers) depth Site.
destruct(preparation_origin _ _ (proj1 M) Site)as(prep & At & Step & Same).
refine(outside_routes _ depth_prepare depth [strlit "set_delegation"] (path_mapped _ _ _ _ M Site) ltac:(vm_compute;reflexivity) _).
intros f N;unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
intros q x args b ls rt L H E e R.
pose proof(lreach_reached _ _ _ _ L)as Lex.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Lex))as Mx.
pose proof(Qz3e8d.named_body x _ args b ls rt deleg_body Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
pose proof(Qz12dc.entry_reached _ _ _ _ _ _ _ _ _ Lex H E)as V.
destruct(Writers _ _ _ (more_reached 1 _ _ _ _ At)(more_reached 1 _ _ _ _ Step) Same (more_reached 1 _ _ _ _ V))as(_ & _ & _ & Empty & _).
right;refine(reached_destroy_empty _ _ M (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ V R)) _).
exact(Empty _ (more_reached 1 _ _ _ _ R) ltac:(change(1<=clock e+1);lia)).
Qed.
End Qz40e9.

Module Qz40ea.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz2d0c Qz18a4 Qz185a Qz10c0 Qz1038 Qz953 Qz188a Qz189f Qz2211.
Local Definition edit_name (balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_site (flag:bool)(p:prog 64):bool:=match p with
| Seq (panLang.Call(Some(None,None)) f _) _ =>bool_decide(f=edit_name flag)
| _=>false end.
Section Edit.
Variable flag:bool.
Local Abbreviation cut := (before_mark (edit_site flag) second_account_tail).
Local Definition edit_args (balance:bool):list(exp 64):=if balance then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Local Definition edit_params (balance:bool):=if balance then [(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])] else [(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control fee_primitive allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. destruct flag;vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=(if flag && negb balance then [edit_args balance] else []) /\
FLOOKUP guest_table(edit_name balance)=Some(edit_params balance,(sender_edit_body balance,One)).
Proof. destruct flag,balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance (caller:state 64 F) args body ls rt key:
code caller=guest_table ->args=edit_args balance ->has_word caller(strlit "sender")key ->
Qz1d0.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem sender_prefix_regions target (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path (edit_site flag) target e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached admission_binding price blob_price_body u ->evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|exact(Wdata u v (f_equal(@memory _ _)Fr)Wu)]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins (edit_site flag) second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct (flag && negb balance)%bool;[destruct Actual as[Eq|[]]|contradiction].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(Wdata en z (f_equal fst Data) Wu)]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init StartW))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.

End Edit.
End Qz40ea.

Module Qz40eb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1 Qz1485.
Local Abbreviation mark:=(binding_name "acct").
Import Qz18a4 Qz40ea.
Section Site.
Variable flag:bool.
Variable target:prog 64.
Local Example shape_checks:first_before mark (edit_site flag) after_check=Some second_account_site /\
arithmetic_prefix mark after_check=true /\spine_slot mark(strlit "sender")after_check=true /\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]second_account_tail.
Proof. destruct flag;vm_compute;repeat split;reflexivity. Qed.

Import Qz18a3 Qz188a Qz19f.
Theorem sender_second_regions input ctxt s0 k out p e lower key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out after_check p ->
caller_path (edit_site flag) target e after_check p ->lower<=clock e ->
has_word p(strlit "sender")key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path (edit_site flag) target e second_account_tail bound /\
has_word bound(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor (regions:word 64->N->Prop),
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall b len a,regions b len ->contained_word b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark (edit_site flag) _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge (edit_site flag) target e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qze0d.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+ intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+ intros storage Below Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia) Below Above Ee).
Qed.

End Site.
End Qz40eb.

Module Qz40ec.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10b7 Qz4c7 Qz822 Qz171 Qz96.
Import Qz2211 Qz1701.
Import Qz40c8 Qz40d6 Qz403f Qz3fb7 Qz248 Qz125c Qz1e3 Qz3bd6.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Definition edit_safe f:=copy_allow f ||in_list point_reach f.
Example edit_closed:forallb(excluded_entry destroy_mark edit_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma edit_no {F} p(s t:state 64 F):code s=guest_table ->excludes_site destroy_mark edit_safe p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(excluded_reach _ _ edit_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Theorem sender_destroy_arguments {F} root(start b t:state 64 F) balance hp:
mapped start ->reached root start(sender_edit_tail balance)b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
sender_amount_width b balance ->reached(sender_edit_tail balance)b clear_storage t ->
exists mid,reached root start commit_balance mid /\reached commit_balance mid clear_storage t /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
has_word mid(strlit "a")hp /\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Copy & Rest)]];[discriminate Bad|exfalso;refine(edit_no _ _ _ (proj1 Mb) _ Bad);vm_compute;reflexivity|].
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(A & Room & G & Old).
destruct(seq_head _ _ _ _ _ Rest)as[(Bad & _)|[Bad|(mid & Put & Commit)]];[discriminate Bad|exfalso;refine(edit_no _ _ _ (proj1(mapped_preserved _ _ _ _ Copy Mb)) _ Bad);destruct balance;vm_compute;reflexivity|].
assert(Width:forall v,eval u(sender_edit_value balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc & ls & sh & val & z & _ & _ & _ & Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn [restored_bindings]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(scalar_op_width u _ _ v Ev);lia. }
set(off:=sender_edit_offset balance);assert(Small:off<=8)by(unfold off,sender_edit_offset;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
destruct(bounded_store_effect _ _ u mid None _ 32 (increment_eval u _ hp (n2w off) A)
ltac:(rewrite At;pose proof(w2n_lt heap_limit);lia) Width Put)as(Gm & Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)
as(pc & ls & sh & val & z & _ & _ & _ & Bind).
pose proof(proj1(store_locals u mid _ _ Put))as L.
split;[unfold has_word;rewrite L;exact A|rewrite L,Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End Qz40ec.

Module Qz40ed.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Import Qz403f Qz30c Qz40ec Qz40c8 Qz3fb7 Qz125c Qz1e3.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem sender_destroy_mutation input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
reached(sender_edit_body balance)s clear_storage t ->lower<=clock t ->
exists mid,reached(sender_edit_body balance)s commit_balance mid /\
reached commit_balance mid clear_storage t /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
(forall b len a,regions b len ->contained_word b len a ->memory mid a=memory s a) /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(step_call (strlit "a") One (strlit "get_account") [Var Local(strlit "addr")] (sender_edit_tail balance) s destroy_mark clear_storage t ltac:(destruct balance;vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Run)
as[(pc & ls & rt & Ent & At0)|(pc & ls & rt & value & z & Ent & Get & Shape & Ret & Rest)].
{ pose proof(Qz125c.entry_body _ _ _ _ _ _ (proj1 Ms) Ent)as E;change(pc=function_body guestFn_get_account)in E;subst pc.
exfalso;refine(edit_no _ (set_locals ls(dec_clock s)) _ (proj1 Ms) _ At0);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Self (bound_run _ _ _ _ _ _ _ _ _ Ent))as Enter.
pose proof(reached_child _ _ _ _ _ _ Self (continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Get Shape Ret))as Next.
destruct Ent as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with reached _ ?st _ _=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(path_clock_bound _ _ _ _ Rest)as Rem;change(clock t<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_destroy_arguments _ s b t balance h Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qze0d.reached_byte_order _ _ _ _ At);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid;split;[exact At|split;[exact Commit|split]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_ & _ & Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside (conj Left Right)).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qz40ed.

Module Qz40ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qz40d5 Qz3fb7 Qz403f Qz40c8 Qz3bd6 Qz248 Qz1dd Qz1e3 Qz125c Qz119.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Import Qz174d Qz1813.
Import Ast.
Import Qz2d07 Qzdf4 Qz1578 Qzd Qz1564 Qza0 Qzf Qz1d0 Qzb Qz9cc Qza01 Qz848 Qz2ef.
Import Qz2d08 Qz2d09 Qzdf8 Qz822 Qz2c1 Qz9a8 Qz89e Qz1dd Qzc7.
Import extra.
Import Qz2d0a Qz1883 Qz1fd5 Qzd85 Qz19f Qzdf7 Qza1.
Import Qzdf2 Qzdf9 Qzb0 Qz2c1 Qz171 Qza27.
Import Qz2d0b Qz40d6.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Theorem sender_commit_empty (s e:state 64 F) val:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
reached commit s clear_storage e ->empty_transaction_storage e.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q (Lu & Cu & J & Cap & Sl & Rt) A V Run.
destruct(seq_head _ _ _ _ _ Run)as[(Bad & _)|[Lft|(u & Write & Rest)]];[discriminate Bad|avoid_wd (proj1 M) Lft|].
destruct(withdraw_binary s u (strlit "set_account") (Var Local(strlit "addr")) (Var Local(strlit "a")) (function_body guestFn_set_account) key val (proj1 M)ltac:(vm_compute;reflexivity) A V Write)
as(en0 & fin0 & rv0 & Exec0 & K0 & Val0 & Entry0 & Exit0).
assert(Me0:mapped en0)by(change(mapped(state_frame en0));rewrite Entry0;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en0 fin0 rv0 eq_refl Exec0)as(u0 & Put0 & End0).
pose proof(eq_trans Exit0(direct_return_frame _ _ _ _ End0))as Out0.
destruct(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en0 Entry0 (conj Lu(conj Cu(conj J(conj Cap(conj Sl Rt))))))as(L0 & C0 & J0 & Cap0 & Sl0 & Rt0).
destruct(ordinary_sender_write_call en0 u0 bs pl rows n bo arr tx log buf cell dir floor extra (Var Local(strlit "addr"))(Var Local(strlit "a")) key val
Me0 L0 C0 Low Past Tx Floor Cell Buf Code J0 Cap0 K0 Val0 Q Put0)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl0)as(Sv & Root).
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached (DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0) _ _ _ =>
destruct(step_call key0 sh0 f0 xs0 tail0 u destroy_mark clear_storage e ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Rest)
as[(body & ls & rt & Ent & At)|(pc & ls & sh & v & mid & (vs & Args & L & _) & Call & _ & _ & Tail)] end.
{ pose proof(Qz125c.entry_body _ _ _ _ _ _ (proj1 Mu) Ent)as E;change(body=function_body guestFn_acct_is_empty)in E;subst body;avoid_wd (proj1 Mu) At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
set(b:=set_var (strlit "e") v(set_locals(locals u)mid))in Tail.
pose proof Lv as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q0 & ys & Eq & (Access & Field) & _).
assert(Up:empty_transaction_storage b).
{ exists tx,storage;unfold leaf_table_slot,root_known_empty,gas_cell;change(globals b=globals u)in G;change(memory b=memory u)in Mem;change(memaddrs b=memaddrs u)in D.
rewrite G,Mem,D;change(FLOOKUP(globals(state_frame u))(strlit "ts")=Some(ValWord tx) /\
(memaddrs(state_frame u)(tx+n2w 32)%w /\memory(state_frame u)(tx+n2w 32)%w=Word storage) /\memory(state_frame u)(storage+n2w 56)%w=Word(n2w 0)).
rewrite Out0;refine(conj Ts(conj(conj Access Sv) _));exact(eq_trans Root Rt0). }
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad & _)|[Test|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ _ _ _ E Mb)) Done].
destruct(reached_step _ _ _ _ Test)as[(Bad & _)|(q & x & Edge & Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached (if ?cond then _ else _) _ _ _=>destruct cond;[|avoid_wd (proj1 Mb) Later] end.
destruct(discard_head _ _ _ _ _ Later)as[(Bad & _)|(body & ls1 & rt & Ent & At)];[discriminate Bad|].
pose proof(Qz125c.entry_body _ _ _ _ _ _ (proj1 Mb) Ent)as Eq1;change(body=function_body guestFn_destroy_account)in Eq1;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad & _)|[First|(z & E & Done)]];[discriminate Bad| |avoid_wd (proj1(mapped_preserved _ (set_locals ls1(dec_clock b)) _ _ E Mb)) Done].
destruct(discard_head _ _ _ _ _ First)as[(Bad & _)|(bb & ls2 & rt2 & Ent2 & At2)];[discriminate Bad|].
destruct(destroy_binds (set_locals ls1(dec_clock b)) _ _ _ _ (proj1 Mb) Ent2)as(-> & _).
destruct(destroy_entry_only (set_locals ls2(dec_clock(set_locals ls1(dec_clock b)))) _ _ (proj1 Mb) At2 ltac:(vm_compute;reflexivity))as(_ & ->).
exact Up.
Qed.
End SenderCommit.
End Qz40ee.

Module Qz40ef.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Import Qz18a1.
Import Qz2211 Qz10b6 Qzdf2 Qz2212 Qz1485 Qzdfe.
Import Qz188a Qz18a3 Qz2d05.
Import Qz2d06 Qz2d0b Qz2226 Qzd6c Qz1493 Qz19f.
Import Qz40ed Qz40ee Qz40ec Qz3fb7 Qz40c8 Qz30c Qz125c Qzd85.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem sender_edit_empty input ctxt s0 k out price s t lower balance bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
reached(sender_edit_body balance)s clear_storage t ->lower<=clock t ->empty_transaction_storage t.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(sender_destroy_mutation input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut)
as(mid & Visit & Commit & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(seq_head _ _ _ _ _ Commit)as[(Bad & _)|[Call|(u & Exec & Done)]];[discriminate Bad| |exfalso;refine(edit_no _ _ _ (proj1(mapped_preserved _ _ _ _ Exec Mm)) _ Done);vm_compute;reflexivity].
destruct(discard_head _ _ _ _ _ Call)as[(Bad & _)|(body & ls & rt & Ent & At)];[discriminate Bad|].
pose proof(Qz125c.entry_body _ _ _ _ _ _ (proj1 Mm) Ent)as E;change(body=function_body guestFn_modify_state_commit)in E;subst body.
destruct Ent as(vs & Args & Look & _).
cbn [extra.OPT_MMAP eval]in Args;unfold has_word in A,V;rewrite A,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Arg:has_word(set_locals ls(dec_clock mid))(strlit "addr")key /\has_word(set_locals ls(dec_clock mid))(strlit "a")copied).
{ unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <-;split;reflexivity. }
exact(sender_commit_empty bs pl rows n bo arr tx log buf cell dir floor regions key storage (set_locals ls (dec_clock mid)) t copied Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q
(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage mid (set_locals ls (dec_clock mid)) eq_refl
(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))) (proj1 Arg) (proj2 Arg) At).
Qed.
End Qz40ef.

Module Qz40f0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2c1 Qz2be.
Import Qz18a0 Qz188f Qz5f6 Qz1d5.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Qz18a1 Qz2d0d Qz2d12 Qz2d14 Qz188a Qz2226.
Import Qz2d10 Qz2d15 Qz2d17 Qz1847 Qzd44.
Import Qz40eb Qz40ea Qz40ef Qz18a4 Qz2211 Qzd85.
Definition edit_f(flag:bool):=if flag then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_x(flag:bool):list(exp 64):=if flag then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Theorem price_sender_empty flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path (edit_site flag) target e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->
reached admission_binding p body (set_locals ls(dec_clock e)) ->
Qz1d0.entry_call e(edit_f flag)(edit_x flag)body ls rt ->
reached body (set_locals ls(dec_clock e)) (function_body guestFn_destroy_storage)t ->lower<=clock t ->empty_transaction_storage t.
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above (Lp & Cp & Ep) PathB Ent Destroy TimeT.
destruct(cut_binding_edge (edit_site flag) target e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls0 & rt0 & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Qz18a1.check_decl Look)as ->.
set(en:=set_locals ls0(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qz18a1.check_sender_argument p vs check ls0 rt0 C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt0);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia) SB ltac:(lia) Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz & Cz & Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
assert(Re:reached admission_binding p after_check bound)
by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:has_word bound(strlit "sender")key)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
assert(High:forall b len,regions b len ->w2n bs<=w2n b)by(intros b len [[_ Hi]|[-> ->]];lia).
destruct(sender_second_regions flag target input ctxt s0 k out bound e lower key D U P Out (reached_trans _ _ _ _ _ _ Site Re) Tail Cut Sb)
as(q & Seen & Way & Send & Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor regions SB ltac:(lia) Low Buf ltac:(lia) High Q Lz Cb)as(Lq & Cq & _ & Saved).
pose proof(Saved storage ltac:(lia) Above Ez)as Eq.
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(Jp & _);rewrite J in Jp;injection Jp as <-.
destruct(sender_prefix_regions flag target (fun _=>True) input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site Second Way Cut Bo (proj1(Names _ _ Second)) SB Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Send Above High
ltac:(auto) ltac:(auto) ltac:(auto) (conj Lq(conj Cq Eq)) Logic.I)as((Le & Ce' & Ee) & _).
assert(Name:has_word e(strlit "sender")key).
{ unfold has_word;rewrite(Qzb4d.spine_slot_sound _ _ _ _ _ (strlit "sender") Way ltac:(destruct flag;vm_compute;reflexivity));exact Send. }
pose proof(path_code _ _ C _ _ (cut_path_reaches _ _ _ _ _ Path))as CodeE.
destruct(Qz2d0d.sender_edit_entry flag e (edit_x flag) body ls rt key CodeE eq_refl Name Ent)as(-> & Addr).
set(ent:=set_locals ls(dec_clock e))in *.
exact(sender_edit_empty input ctxt s0 k out p ent t lower flag bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site PathB Bo (proj1(Names _ _ PathB)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(High b len O);lia)
SB Bs Arr Floor Tx Low Buf ltac:(lia) Fit Q Addr Le
(withdrawal_scan_catalog_frame e ent _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ce') Above Ee Destroy TimeT).
Qed.
End Qz40f0.

Module Qz40f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Import Qzd85 Qz18c4 Qz169d Qz33b Qz186a Qz18d8 Qz2e9 Qz96 Qz12c.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2d90 Qz1029 Qz3e31.
Import Qz40ea Qz40f0 Qz2791 Qz157b Qz1038.
Section Edit.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Fixpoint edit_spine(p:prog 64):bool:=match p with
|Seq a b=>if edit_site flag p then negb(mentions f b) else negb(mentions f a)&&edit_spine b
|Dec _ _ _ b=>edit_spine b
|DecCall _ _ g _ b=>negb(bool_decide(g=f))&&edit_spine b
|_=>false end.
Lemma spine_call {F}(en e:state 64 F) p q args:
edit_spine p=true ->lreach p en q e ->calls_here q f args ->
exists tail,caller_path(edit_site flag)(Seq(panLang.Call(Some(None,None)) f args)tail)e p en.
Proof.
revert en;induction p;intros en Check At Here;cbn [edit_spine]in Check;try discriminate Check.
all: lazymatch type of At with
|lreach (Seq ?a ?b) _ _ _ =>
destruct(edit_site flag(Seq a b))eqn:H in Check;
[apply negb_true_iff in Check;
destruct(lreach_seq _ _ _ _ _ _ _ At Here)as[First|(z & Run & Bad)];
[|rewrite(mentions_site _ _ _ _ _ _ Bad Here)in Check;discriminate];
unfold edit_site in H;destruct a;try discriminate H;
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end;
destruct(lreach_plain _ _ _ _ _ First)as(-> & ->);destruct Here as(-> & ->);exists b;apply at_mark;exact H
|apply andb_true_iff in Check as(No & Next);apply negb_true_iff in No;
destruct(lreach_past _ _ _ _ _ _ _ At Here No)as(z & Run & Rest);
destruct(IHp2 z Next Rest Here)as(tail & Way);exists tail;eapply after_seq;eassumption]
|lreach (Dec _ _ _ _) _ _ _ =>
destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v & Read & Sh & Rest);
destruct(IHp _ Check Rest Here)as(tail & Way);exists tail;eapply after_dec;[reflexivity|exact Read|exact Sh|exact Way]
|lreach (DecCall _ _ _ _ _) _ _ _ =>
apply andb_true_iff in Check as(No & Next);
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ At)as[(-> & _)|(pc & ls & rt & val & mid & Call & Run & Sh & Rt & Rest)];
[destruct Here as(-> & _);apply negb_true_iff in No;assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|
destruct(IHp _ Next Rest Here)as(tail & Way);exists tail;eapply after_bind;[reflexivity|exact Call|exact Run|exact Sh|exact Rt|exact Way]]
end.
Qed.
End Edit.
Section Site.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Lemma sender_spine {F}(en e:state 64 F) q args:
lreach tx_body en q e ->calls_here q f args ->
exists mid tail,evaluate(Qz9ab.fresh_tx_call,en)=(None,mid) /\args=edit_x flag /\
caller_path(edit_site flag)(Seq(panLang.Call(Some(None,None)) f args)tail)e(transaction_after_fresh false)mid.
Proof.
intros Path Here.
assert(All:allcalls f tx_body=[edit_x flag])by(destruct flag;vm_compute;reflexivity).
pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as A;rewrite All in A;destruct A as[Eq|[]].
rewrite tx_body_split in Path.
destruct(lreach_past _ _ _ _ _ _ _ Path Here ltac:(destruct flag;vm_compute;reflexivity))as(mid & Run & Rest).
destruct(spine_call flag mid e (transaction_after_fresh false) q args ltac:(destruct flag;vm_compute;reflexivity) Rest Here)as(tail & Way).
exists mid,tail;exact(conj Run(conj(eq_sym Eq)Way)).
Qed.
End Site.
End Qz40f1.

Module Qz40f2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.
Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qz188b Qz188c Qz1883 Qz1887 Qzb4d Qz2e3 Qz1dc Qz24e.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9 Qzdaa Qza14.
Import extra.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6 Qz2be.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.

Import Qz2d14 Qz2d3d Qz2d5a Qz2d0d.
Import Qz2d5b Qz18b1 Qzc7.
Import Qz2d5d Qz2d5e Qz2d56 Qz221f Qz2d5c.
Import Qz1839 Qz188c Qz183a Qz1830.
Import Qz145a.
Import Qz1890 Qz2d58 Qz2d57 Qz19ba Qz1865 Qz19a3 Qzc8f.
Import Qzd14 Qz2d4a Qz2d47.
Import Qz1e33.
Import Qz2d59.
Import Qz18a4 Qzff3 Qz9b0 Qz342 Qz157f Qz1862.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qz257 Qzd6e Qz9af Qz1837 Qz188f Qz1756.
Import Qz2d10 Qz2217 Qz1847 Qzd44 Qz1580 Qzd02 Qz2226.
Import Qzb4d.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Parameters.
Import Qz157a Qz1564 Qzd7f Qzd77 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qza14 Qzb1 Qz1a0.

Import Qz2d1b Qz1756.
Import Qz1e2 Qz157b Qz150d Qz9ab Qz2c1 Qzc7 Qz9c9 Qz7ca.
Import Qz2d5a Qz2d25 Qz2d24 Qz1e33.
Import Qz2d5f Qz2d6f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz40ea Qz40f0 Qz12dc Qzd85.
Section Site.
Variable flag:bool.
Local Example edit_price_path:
first_before(binding_name "price")(edit_site flag)(transaction_after_fresh false)=Some admission_binding.
Proof. destruct flag;vm_compute;reflexivity. Qed.

(* The guarded environment layout and band without the current transaction's return. *)
Theorem guarded_sender_empty tail body ls rt t input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz15.entry_call start tx_body en ->
evaluate(Qz9ab.fresh_tx_call,en)=(None,m) ->
caller_path (edit_site flag) (Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail) e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
Qz1d0.entry_call e(edit_f flag)(edit_x flag)body ls rt ->
reached body (set_locals ls(dec_clock e)) (function_body guestFn_destroy_storage)t ->lower<=clock t ->empty_transaction_storage t.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Ent Destroy TimeT.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") (edit_site flag) _ _ _ _ _ Path edit_price_path)as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached Qz15.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Qz2d04.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
set(target:=Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)in *.
assert(To:reached admission_binding p body (set_locals ls(dec_clock e))).
{ eapply Qz12dc.entry_reached with(f:=edit_f flag)(args:=edit_x flag)(rt:=rt);[eapply reached_child;[exact(cut_path_reaches _ _ _ _ _ Tail)|apply seq_left_run]|split;reflexivity|exact Ent]. }
exact(price_sender_empty flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage
D U P Ro Site Tail Time BoP J Sponge ltac:(lia) Arr Fl ltac:(lia) Low Size Code Fit Qs Sender Above (conj Ls(conj C Empty)) To Ent Destroy TimeT).
Qed.
End Site.
End Qz40f2.

Module Qz40f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Import Qz114a Qz131b Qz1301 Qzebb.
Import Qza0.
Import Qz24e.
Import Qz1d1.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import Qz50f Qz19bd Qz2227 Qz188d Qz50a Qz257 Qzc94 Qz10f8 Qz208 Qz351 Qz15 Qz1e Qzf Qzd Qz1d0 Qz30c Qz7ca Qz2ef Qzff3 Qz1e3 Qza1 Qz1db.
Import alignment.
Import Qzcf9 Qzcfb Qzcfa Qz188e Qza2.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qz2c1 Qzcad Qz351 Qzcaa.
Import Qzce7 Qzcf0 Qza16.
Import words alignment.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qz1bd Qz9cc Qz3c6.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz182e Qz182f Qzdfc Qze0d Qz80b.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz3d5 Qz13fc Qz156d ProtectedGlobal Qz258 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz33f.
Import Qz183c Qz183d Qz1864 Qzd39.
Import Qz188b Qz188c Qz1883 Qz1887 Qz1dc.
Import Qz1890 Qz1885 Qzc41 Qz1884 Qz1886 Qz2e9.
Import Qz1895 Qz189f Qz1888 Qz505 Qzcb4 Qz12f2 Qz1029 Qz16b7 Qz7f8 Qz7f7 Qz10bb Qz1d6.
Import Qz18a0 Qz5f6.
Import Qz18a1 Qz1485.
Import Qz18a4 Qz157f.
Import Qz2d04 Qz2d18 Qz2d1a Qz188a Qzd6e Qz9af Qz1837 Qz188f.
Import Qz2d1b Qz2d1c Qz1580 Qzd02.
Import Qz2d1d Qz1757 Qz19a8 Qz184e Qzd73 Qzcf0 Qz1865.
Import Qz18b2 Qz186a Qz187d Qz187e Qz1874.
Import Qz18a5 Qz189a Qz1830 Qzb4d Qz2d1e.
Import Qz18b1.
Import Qz2d5f Qz19ba Qz2d4a Qz2d56 Qz19a3 Qz221f Qz2d5c.
Import Qz19bf Qz2d71 Qz2d73 Qz2d72 Qz1862.
Import Qz1e33 Qz18cf Qz2d74.
Import Qz2d83 Qz19bd Qz114a Qz10f8.
Import Qz2005.
Import Qz2d7a Qz2d7c.
Import Qzca8 Qzeb Qz6f Qza1 Qzff3 Qzaf Qz7cd Qz5d5 Qz2be Qz96 Qz9b0.
Import Qz19c1 Qzc94 Qzc8e Qz6c5 Qz70 Qz257.
Import Qzc8f Qzc91 Qz351 Qz34e.
Import Qz24e Qz342 Qz2790 Qz1833 Qz1832 Qz2e3 Qz30f.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qzcfb Qz208 Qzd37 Qzd35 Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz250 Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz157b Qz9ab Qz1db Qz1d1 Qz4b6 Qz1e2.

Import Qzc94 Qz19bd.
Import Qz2d86 Qz2d87 Qzcf9 Qz2791.


Open Scope N_scope.

(* timed_beacon_system_at_invoke also exporting that the system entry state shares globals and memory with b. *)
Theorem timed_beacon_tx input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached Qz15.entry_call start beacon_call_site b /\lower<=clock b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\lower<=clock sys /\
globals sys=globals b /\memory sys=memory b /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.

destruct(reached_transaction_history_path start sc M Site)as(init & head & ordinal & ls0 & val & last & Seen & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Ti.
destruct(before_loop_system_returns input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia) ltac:(lia))
as(b & bret & h & hret & Rb & _ & Beacon & _ & _ & Ch & Hist & Ci & _).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S & A).
pose proof Beacon as Run;rewrite A in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid0 & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(function_body guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as Eq;subst pc.
assert(Rsys:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Rsys)as Tsb.
destruct(timed_beacon_witness_catalog input ctxt s0 k b _ lower D Rb Rsys ltac:(lia) U P)as(bo & arr & pl & rows & n & bs & cell & Ws & Pl & Sp & Lo & Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End Qz40f3.

Module Qz40f4.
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
Import Qzd Qz257 Qzb Qz150d Qz45e Qz30c Qz1e Qz2ef Qz1d0 Qz1e3 Qzf Qz819 Qz1e2 Qz1755.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz15 Qz7ca Qz257 Qz1d0 Qz1dd Qzd Qzf Qz26 Qz45f Qz1e Qz2c4 Qzd9f Qz1e3 Qza0 Qz782 Qz1e2 Qz2ef Qz30c Qzb Qz1ee8 Qz1b41 Qz45e Qza01 Qz84f Qz2008 Qz1f62 Qz2c1 Qz1b7f Qz87e Qz2015 Qz2016 Qz1fe7 Qz1fe0 Qz783 Qz139 Qz11c Qz11d Qz0 Qz1308 Qz12f2 Qzcf0 Qz208 Qzcf9 Qz9af Qzd02 Qz819 Qzcfb Qzcfa Qz208a Qz209e Qz209a Qz2099 Qz2098 Qz150d Qz2c8e Qz15af Qz2c98 Qz2d03 Qz2d02 Qz1755 Qz1864 Qz1862 Qz2791 Qz19ba Qz19a3 Qz19bf Qz2d7a Qz19c0 Qz114a Qz10f8 Qz188e Qz2d88 Qz2d89 Qz17fa Qz19bc Qz2d8a Qz19c3 Qz2de8 Qz2de9 Qz2dea Qz2208 Qz222d Qz2df0 Qz2df1 Qz1f70 Qz2df3 Qz2df4 Qz2df5 Qz2df6 Qz2a32.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2ac3 Qz2df7.
Import Qz2df8 Qz2df9 Qz2a33 Qz2c85 Qz40f3 Qz222e Qz2c78.
Definition sender_guard_data(start en:state 64 HostMemory.HostMemory) lower:=
exists b bo arr pl rows n bs ws,
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) /\
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) /\
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter) /\
mapped b /\encoded_descriptor_seed start b bo arr /\w2n ws+8<=w2n bs /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n bo /\w2n bo<=w2n arr /\w2n(block_key_address bs)+64<=w2n arr+128 /\guard en.
Theorem sender_guard_at input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->reached Qz15.entry_call start tx_body en -> lower+1<=clock en ->
sender_guard_data start en(lower+1).
Proof.
intros D start U P Res64 Ren Time.
assert(Res:timed_package_for62 (fun ws=>w2n sponge_frontier<=w2n ws) start(lower+1)).
{
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res64 b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_tx input ctxt s0 k en(lower+1)D U P Ren Time)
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
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & BodyGap & Spans).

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
assert(JointAt:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz15.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
exists b,bo,arr,pl,rows,n,bs,ws.
refine(conj Init(conj Body(conj (fun iter T R=>proj1(Spans iter T R))(conj(path_mapped _ _ _ _ M Rb)(conj Seed(conj Low(conj Sponge(conj BsBo(conj BoArr(conj _(proj1(StateAt en Ren Time)))))))))))). lia.
Qed.
End Qz40f4.

Module Qz40f5.
(* A reached creation call comes from an ordinary invocation whose deployability check has returned. *)
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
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
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz15 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb0 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qz208.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import extra.
Import option.
Import Qz6f Qzeb Qzec Qz27c Qz1d5.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd77 Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz8e Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz137 Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ab Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qz1df Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343 Qz250.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz428 Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz30c Qz17ed Qz17ec.
Import words alignment.
Import SourceSemantics Parameters.
Import Qzd80 Qz1cdf Qz20f7 Qz1f5c Qzd77 Qz12c Qz1ef8 Qze7e Qz150d Qz50f Qz248 Qze0d Qzd6c Qz1314 Qz1813 Qz130e Qz2e75 Qz311a Qz30f0 Qz3122 Qze7d Qz819 Qza12 Qz9c3 Qza01 Qze80 Qze81 Qzdfe Qz145a Qzd7c Qzc46.
Import Qz1cd5.
Import Qz7ca.
Import Qzf Qzd Qz1d0 Qz257 Qzb.
Import Qz15 Qz1e.
Import Qz1e3 Qz509 Qz351 Qz1a0.
Import Qz2ef Qz26 Qz848.
Import Qz45f Qz45e Qz9fa.
Import Qza0.
Import Qzd02.
Import Qz89e.
Import Qzd78.
Import Qzd7f.
Import Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc.
Import Qzdfc Qze7b.
Import Qze85 Qz350.
Import finite_map alist.
Import panSem.
Import Qzf Qzd Qz1d0.
Import panProps.





Import Qzd14 Qza01.















Import Qz9ab.











Import Qz1d6 Qze75 Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qzd0e.
Import Qze7b.
Import Qze85 Qz350.
Import Qza14 Qzcf7 Qzafb.
Import Qz7ca.
Import Qzf Qzd Qz1d0 Qz257 Qzb.
Import Qz15 Qz1e.
Import Qz1e3 Qz509 Qz351 Qz1a0.
Import Qz2ef Qz26 Qz848.
Import Qz45f Qz45e Qz9fa.
Import Qza0.
Import Qzd02.
Import Qz89e.
Import Qzd78.
Import Qzd7f.
Import Qz9cc.
Import Qzdfc.
Import Qze0f.
Import Qz822.
Import Qz9aa.
Import Qze79 Qzd0f.
Import Qz30c Qz17ed Qz3121 Qz3123.
Import Qz17f0 Qz1f0d Qz3124 Qz17ee Qz3125.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

Import Qz351 Qz1db.
Import Qz348 Qz50d Qz190d Qz353 Qz350 Qz34d Qzd9c Qz3140 Qz3141 Qz3784 Qz3782.
Import Qz50a.
Import Qz3b2f.
Definition precreate_data (start:state 64 HostMemory.HostMemory) msg site q sc els e u ls rt val mid c:=
In site [system_route;invoke_message] /\q=site /\reached Qz15.entry_call start site sc /\has_word sc(strlit "m")msg /\
Qz1d0.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]route_body els One /\
e=set_locals els(dec_clock sc) /\reached site sc route_body e /\has_word e(strlit "msg")msg /\
follows_route out_path route_body e route_site u /\follows_route[seq_first;conditional_yes]route_site u create_branch u /\
reached Qz15.entry_call start create_branch u /\reached route_site u create_branch u /\has_word u(strlit "msg")msg /\
Qz1d0.entry_call u(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt /\
evaluate(function_body guestFn_account_deployable,set_locals ls(dec_clock u))=(Some(panSem.Return val),mid) /\
reached create_branch u Qz34d.creation_body c /\state_frame c=state_frame mid /\clock c<=clock mid /\
has_word c(strlit "msg")msg /\reached Qz15.entry_call start Qz34d.creation_body c.
Theorem precreate_back (start c:state 64 HostMemory.HostMemory):mapped start ->
reached Qz15.entry_call start Qz34d.creation_body c ->
exists msg site sc els e u ls rt val mid,precreate_data start msg site site sc els e u ls rt val mid c.
Proof.
intros Map Rc;pose proof(proj1 Map)as C.
destruct(recover_exact_caller _ _ _ _ _ start c creation_callers C Rc)as(p & v & m & lc & In0 & Rv & Mv & Mc & Ec & Eqc & VC).
destruct In0 as[<-|[]].
rename m into msg.
destruct(recover_route _ _ _ _ start v create_route_checked C Rv)as(e & Re & Steps).
destruct(recover_exact_caller _ _ _ _ _ start e route_callers C Re)as(site & sc & m & els & In2 & Rsc & Msc & Me & Enter & Ee & CE).
pose proof(routed_local _ _ _ _ (strlit "msg") e v create_route_checked ltac:(vm_compute;reflexivity)(path_code _ _ C _ _ Re)Steps)as Lm.
assert(m=msg)by(unfold has_word in Mv,Me;rewrite Mv,Me in Lm;injection Lm as E0;exact(eq_sym E0)).
subst m.
change(follows_route(out_path++[seq_first;conditional_yes;binding_tail;seq_second])route_body e creation_call v)in Steps.
destruct(follows_app _ _ _ _ _ _ Steps)as(p & u & Prefix & Suffix).
destruct(output_prefix_slot e u p (path_code _ _ C _ _ Re) Prefix)as(Slot & ->).
assert(Ru:reached Qz15.entry_call start route_site u)by exact(reached_trans _ _ _ _ _ _ Re(route_reaches _ _ _ _ _ Prefix)).
pose proof(follows_app [seq_first;conditional_yes][binding_tail;seq_second]route_site u creation_call v Suffix)as(q & b & Pick & Rest).
pose proof Pick as Shape;rewrite(proj2 wrapper_route)in Shape.
destruct Shape as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & Q & T);cbn[descend]in D1,D2;injection D1 as <-;injection D2 as <-;subst q u2.
assert(b=u)by(inversion E1;subst;inversion E2;subst;reflexivity).
subst b.
pose proof(route_reaches _ _ _ _ _ Pick)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Ru Inner)as Rb.
destruct Rest as(cont & z & [= <-] & Bind & f & y & [= <-] & Guard & _ & T);subst y.
change(child_run create_branch u deploy_cont z)in Bind;change(child_run deploy_cont z creation_call v)in Guard.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ u z deployable_edge_checked (path_code _ _ C _ _ Rb) Bind)as(pc & ls & rt & val & mid & EnterD & RunD & ->).
assert(Tail:reached create_branch u creation_call v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Guard]).
unfold deploy_cont in Guard;inversion Guard;subst.
lazymatch goal with E:evaluate(If collision_guard collision_stores panLang.Skip,_)=(None,_) |- _=>apply collision_fallthrough in E;subst end.
pose proof(Qz125c.entry_body u _ _ _ _ _ (path_code _ _ C _ _ Rb) EnterD)as Body;change(pc=function_body guestFn_account_deployable)in Body;subst pc.
assert(Mu:has_word u(strlit "msg")msg)
by(unfold has_word in Mv |- *;cbn[set_var set_locals locals]in Mv;rewrite FLOOKUP_UPDATE in Mv;exact Mv).
exists msg,site,sc,els,(set_locals els(dec_clock sc)),u,ls,rt,val,mid.
unfold precreate_data.
assert(Late:clock(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid))))<=clock mid)by(change(clock mid-1<=clock mid);lia).
repeat match goal with |- _ /\ _=>split end;try assumption;try reflexivity.
exact(reached_trans _ _ _ _ _ _ Tail VC).
Qed.
End Qz40f5.

Module Qz40f6.
(* The opened state of every launched creation, from the launch alone. *)
(* The packet of every driver head launched by an ordinary message call. *)
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.

Import Qz393e Qz18dc.

Import Qz393f Qzd80 Qzd77 Qza01.

Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz3692 Qz190f.
Import Qz368f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Import Qz368f.
Import Qz318d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.

Import alignment.
Import Qz340.
Import Qz3942 Qz3a4d Qz3143 Qz3940 Qz3692.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz9b.
Import Qz9d.
Import Qzede.
Import Qzc4.
Import Qz9c.
Import Qz377.

Import Qzd6c.
Import Qz359e Qz30fc Qz360e Qz360f Qz3610 Qz361a Qzed2 Qze0e Qz261a Qz2629 Qz3a52 Qz3694 Qz36a8.
Import Qz36a9 Qz3a6f Qz36aa.

Import Qz1dd.
Import Qzda0.
Import Qz78f.
Import Qz1b7c.
Import Qz95a.

Import Qz3a70.

Import Qz3a4e Qz36b0 Qz3a71 Qz3a72 Qz2dad Qz340.
Import Qz2008.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1b41.

Import Qz1ee8.
Import Qz1eec.
Import Qzf1f.
Import Qz2659.

Import Qz3792 Qz3a73 Qz3a74 Qz3549 Qz3052 Qz3050 Qz3051 Qz2db5 Qz31a3 Qz31eb Qz30e7 Qz2706 Qz1928 Qz19b9 Qz1f62 Qz2e71 Qz360e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz782.
Import Qz2df.
Import Qz80b.
Import Qz352.
Import Qz3302.
Import Qz3300.
Import Qzd6e.
Import Qz45e.


Import Qz1feb.
Import Qz2018.


Import Qz3301.
Import Qz14fd.
Import Qza12.
Import Qz3303.

Import Qz3a54 Qz3aa1 Qz3a75 Qz3a96 Qz3140 Qz3a9b Qz3941 Qz3942 Qz3a71 Qz353 Qz350 Qz4b6 Qz351 Qz1db Qz3767 Qza14 Qz3143 Qz3141 Qz3793 Qz330e Qz2ba5 Qz2b8d.
Import Qz37db.
Import Qz2df9.
Import Qz50f.
Import Qz30c.
Import Qz3117.
(* lh *)
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz368f Qz3b2f Qz3141 Qzd9b Qzd9c Qz350 Qz353 Qz34d.
Import Qz348.
Import Qz4b1.
Import Qz1cd5.
Import Qz769.
(* cl *)
(* A system message has a recipient, so it never takes the creation branch. *)

Import Qz3b55 Qz3a93 Qz3aad Qz3a54 Qz3a9b Qz2b8d Qz2bc3 Qz19b9 Qz14fd Qz1565 Qza12 Qze0d.
Import Qz3b56.
Import Qz1d1 Qzdde Qz86f Qz365d Qz2e4.
Import Qz3aa3 Qz3b54 Qz3b43 Qz3942 Qz3b59.
Local Opaque evaluate guest_table guestAst.
(* The opened state of a creation message, whether or not its preparation raises. *)
Import Qz40f5 Qz18c4 Qzd85.
Theorem creation_entry_reached input ctxt s0 k lower (c:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start (lower+1) ->saved_pair_words Qz15.entry_call start (lower+1) ->
later_system_returns start(lower+1) ->later_transaction_returns start(lower+1) ->timed_package_residuals64 start(lower+1) ->
lower+1+1<=clock c ->reached Qz15.entry_call start Qz34d.creation_body c ->
exists sc bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base,
created_entry start (lower+1) sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base.
Proof.
intros D start U P Systems Txs Rest TimeP R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(precreate_back start c M R)as(msg & site & sc & els & e & u & lsd & rtd & val & mid &
In0 & _ & Rsc & Msc & Enter & Ee & CE & Me & Steps & Pick & Ru & _ & Mu & EnterD & RunD & DC & SameC & Late & Mc & Rc).
assert(ToP:reached site sc Qz34d.creation_body c).
{ exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Pick) DC))). }
pose proof(path_clock_bound _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k (lower+1) sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE) Me Steps Pick). }
pose proof(invocation_facts_hold input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(invocation_links_hold input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve & Links & FeeSite).
pose proof Facts as(e1 & b1 & bo1 & arr1 & pl1 & rows1 & n1 & bs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (env & Indexed) & _).
assert(Indexed1:indexed_admission start sc env (lower+1)).
{ destruct Indexed as((pr & md & R1 & R2 & R3 & R4 & R5 & R6) & pre & mid0 & fst0 & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & ws0 & cells0 & (A1 & A2 & A3 & A4 & A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(created_entry_holds input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P
(fun m0 Hm=>ordinary_warm_orders_hold input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia) Hm)
(invocation_read_area input ctxt s0 k (lower+1) (lower+1) sc env D U P Systems Txs Indexed1 (N.le_refl _)) Facts Reserve Links (FeeSite (ex_intro _ env Indexed1))
Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia) DC SameC Mc)
as(bo & arr & pl & rows & n & bs & ws & tx & log & buf & dir & floor & fence & first & packet & stop & base & Entry & WarmC & ReadsC).
exists sc,bo,arr,pl,rows,n,bs,ws,msg,tx,log,buf,dir,floor,fence,first,packet,stop,base;exact Entry.
Qed.
Import Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz3f6e Qz87a Qz3c6a Qz87e Qz7ca Qz1e33 Qz45f.
Theorem covered_creation_empty:covered_starts(fun _ _ s0 k=>forall c,reached Qz15.entry_call (set_clock k s0) Qz34d.creation_body c ->empty_transaction_storage c).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup (covered_both _ _ (covered_more 3 _ covered_facts)(covered_more 3 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & _) c Root.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+3) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).
destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & _).
destruct(creation_entry_reached input ctxt s0 (k+3) 1 (more_clock 3 c) D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (more_reached 3 _ _ _ _ Root))
as(sc & bo & arr & pl & rows & n & bs & ws & msg & tx & log & buf & dir & floor & fence & first & packet & stop & base & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Cold & _) & _).
exact(storage_before_empty _ _ _ Cold).
Qed.
End Qz40f6.

Module Qz40f7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qzf Qzd Qz16 Qz15 Qz1e Qz1d0 Qz1e3 Qz26 Qz45f Qz87a Qz87e Qz7ca Qz2ab Qz1e2 Qz6c8 Qz748 Qz29b Qz272 Qz299 Qz30c Qz1e33 Qz3c6a Qz3dc8 Qz2b0 Qz147f Qz1480.
Import Qz784 Qz2e32 Qz2e33 Qz2e34 Qz3f8c Qz3f8d Qz3fb2 Qz3fb3 Qz3fb4 Qz3f6e Qz3e1f Qz3fb5 Qz3fb9 Qz3fba.
Import Qz3fbb Qz3fbd Qz3fc8.
Open Scope N_scope.
Import Qz32e0 Qz37db Qz7ca Qz1e33 Qz7b1 Qz7b0.
Import Qz3ff7.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import Qz40cd Qz40ce Qz40cc Qz40cf Qz3fc7 Qz3fb7 Qz40c9 Qz342 Qz248 Qz33f Qz310 Qz9b0 Qz1481 Qz1482 Qz14a3 Qz1dd Qz7b1 Qz7b0.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz40d0 Qz40d4 Qz1514 Qz4043 Qza0 Qz144c Qzd7f Qz119 Qz1e.
Import Qz40de Qz40df Qz40e0 Qz40e1 Qz3ed6 Qz3eca Qz3e8d Qz3701 Qz150d Qz116e Qz2ef Qz1029 Qzd37 Qz1f91 Qz9af Qz30f.
Import Qz403f Qz248 Qz12dc Qz3f6c Qz3f6d.
Import Qz206 Qz207 Qz403d Qz400a Qz40e2 Qz40e3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Qz1c9f Qz125c Qz40e4.
Import Qzd85 Qzb Qz40e7 Qz40e8 Qz2c4 Qz3ba Qz85c Qz3c37 Qz3192.
Import Qz40e9 Qz40f6 Qz34d Qz3e31 Qz169d Qz3bd6 Qza1 Qz1bd Qz19f Qz12c.
Local Abbreviation creation:=(function_body guestFn_process_create_message).
Lemma creation_direct_memory (c x:S) q args:mapped c ->
lreach creation c q x ->calls_here q(strlit "destroy_storage")args ->
memory_globals x=memory_globals c.
Proof.
intros M L H.
cbv [function_body guestFn_process_create_message body] in L.
destruct(Qz169d.lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & u & E & Run & _ & _ & Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(Qz3e8d.named_body c _ _ b ls rt snapshot_body M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(Qz3e31.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v & _ & _ & Tail).
destruct(Qz3e31.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z & _ & Later)].
- destruct(Qz3e31.lreach_plain _ _ _ _ _ First)as(_ & ->).
exact(depth_snapshot_memory _ _ _ Run).
- pose proof(Qz3e31.mentions_site _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Theorem direct_creation_destroy:covered_starts(fun _ _ s0 k=>
outside_writer(set_clock k s0) creation (strlit "destroy_storage")).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts covered_creation_empty)).
intros input ctxt s0 k ((M & _) & Empty) c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(lreach_reached _ _ _ _ L)as Lex.
pose proof(path_code _ _ (proj1 Mc) _ _ Lex)as Cx.
destruct(destroy_binds x args b ls rt Cx E)as(-> & _).
destruct(destroy_entry_only(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_ & ->).
pose proof(reached_trans _ _ _ _ _ _ R(Qz12dc.entry_reached _ _ _ _ _ _ _ _ _ Lex H E))as Site.
right;refine(reached_destroy_empty _ _ M Site _).
destruct(Empty c R)as(tx & tab & Ts & (Access & Slot) & Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ leaf_table_slot x tx 32 tab /\root_known_empty x tab).
unfold leaf_table_slot,root_known_empty,gas_cell;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End Qz40f7.

Module Qz40f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2041 Qz2d8f Qz1758 Qz1d1 Qzdaa Qz34d Qz350 Qz86f Qz34c Qzc58 Qz7ce Qz18d7 Qz785 Qz489 Qza1 Qza0 Qz505 Qz1e Qz15 Qz2ef Qz1e3 Qz1d0 Qz1dd Qz30f Qz487 Qz488 Qz483 Qz136 Qz377 Qz1a0 Qz9b Qzdfe Qzf Qzd Qzb Qz1e2 Qza14 Qz1d6 Qzd2 Qz344 Qz348 Qzb0 Qz2c4.
Import Qzd85 Qz18c4 Qz169d Qz33b Qz186a Qz18d8 Qz2e9 Qz96 Qz12c.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2d90 Qz1029 Qz3e31.
Local Abbreviation increment:=(discard_call(strlit "increment_nonce")[Var Local(strlit "target")]).
Local Abbreviation clear:= (discard_call(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear after_creation_clear)).
Theorem nonce_prefix {F}(en site:state 64 F)msg tx fence q args:
mapped en ->has_word en(strlit "msg")msg ->storage_before en tx fence ->
lreach creation_body en q site ->calls_here q(strlit "increment_nonce")args ->
exists z,reached creation_body en after_creation_clear z /\
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],z)=(None,site) /\
reached creation_body en (Seq increment create_route) site /\
args=[Var Local(strlit "target")] /\
memory_globals z=memory_globals en /\memaddrs z=memaddrs en /\be z=be en /\
forall key,gas_cell en msg 32=Word key ->has_word z(strlit "target")key.
Proof.
intros M Msg Storage Path Here.
change(lreach (DecCall(strlit "snapshot") One (strlit "state_snapshot") [] target_decl)en q site)in Path.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Path)as[(-> & _)|(p & ls & rt & value & mid & Ent & Snap & S1 & S2 & DecPath)].
{ destruct Here as[X _];discriminate. }
assert(Step:child_run creation_body en target_decl (set_var(strlit "snapshot")value(set_locals(locals en)mid))).
{ cbv [creation_body function_body guestFn_process_create_message body];econstructor;eassumption. }
destruct Ent as(vs & Args & Look & Tick).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in *.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 10(strlit "state_snapshot")eq_refl vs p ls rt Look (set_locals ls(dec_clock en))mid _ (proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D & _ & B & _).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
destruct(Qz3e31.lreach_dec _ _ _ _ _ _ _ _ _ DecPath Here)as(v & Read & Sh & SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(shaped_one v(eq_sym Sh)). }
destruct Word as(w & ->);set(caller:=set_var(strlit "target")(ValWord w)d)in *.
assert(Rc:reached creation_body en (Seq clear after_creation_clear)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qz3e31.lreach_past _ _ _ _ _ _ _ SeqPath Here eq_refl)as(z & Clear & Rest).
assert(Rz:reached creation_body en after_creation_clear z)by(eapply reached_child;[exact Rc|econstructor;exact Clear]).
unfold after_creation_clear in Rest.
destruct(Qz3e31.lreach_past _ _ _ _ _ _ _ Rest Here eq_refl)as(marked & ExecuteMark & Next).
destruct(Qz3e31.lreach_seq _ _ _ _ _ _ _ Next Here)as[Plain|(y & _ & Bad)].
2:{ pose proof(Qz3e31.mentions_site _ _ _ _ _ _ Bad Here)as X;vm_compute in X;discriminate. }
destruct(Qz3e31.lreach_plain _ _ _ _ _ Plain)as(-> & ->).
destruct Here as[_ Eq];subst args.
assert(AtMark:reached creation_body en (Seq increment create_route) marked)by(eapply reached_child;[exact Rz|econstructor;exact ExecuteMark]).
destruct(plain_call_none caller z _ _ Clear)as(pc & env & sh & v & fin & (argv & Actual & Lookup & Ck) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lookup)as ->.
assert(Empty:storage_before (set_locals env(dec_clock caller))tx fence).
{ refine(carried_storage_before en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(destroy_storage_empty_frame (set_locals env(dec_clock caller)) fin v Md (storage_before_empty _ tx fence Empty) Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1 & _ & B1 & _).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact ExecuteMark|split;[exact AtMark|split;[reflexivity|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]]]].
intros key Cell;assert(Nd:has_word d(strlit "msg")msg)by(unfold d,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(frame_operand_cell d (strlit "msg")32 w Read)as(ptr & Named & ReadCell).
unfold has_word in Nd,Named;rewrite Nd in Named;injection Named as <-.
change(gas_cell mid msg 32=Word w)in ReadCell;unfold gas_cell in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(gas_cell en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as <-.
unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz40f8.

Module Qz40f9.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
(** * Entries of destroy_storage inside increment_nonce *)
Import Qz30f Qz403f Qz40c6.
(** * The only ways to destroy_storage from SELFDESTRUCT and from finish_child *)
Local Abbreviation destruct_body:=(function_body guestFn_op_selfdestruct).
Local Abbreviation finish_body:=(function_body guestFn_finish_child).
Definition destruct_reach:=Eval vm_compute in family_of destruct_body.
Definition finish_reach:=Eval vm_compute in family_of finish_body.
(** The writer that is left out is reached only behind the named call. *)
Definition cut_before l f:=no_destroy l f &&negb(bool_decide(f=strlit "modify_state_commit")).
Lemma destruct_through {F}(s:state 64 F):code s=guest_table ->
(forall x args b ls rt c,reached destruct_body s c x ->calls_here c(strlit "move_ether")args ->Qz1d0.entry_call x(strlit "move_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->
cheap_destroys destruct_body s.
Proof.
intros C All;refine(cheap_through [strlit "move_ether"](cut_before destruct_reach)destruct_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
Lemma finish_through {F}(s:state 64 F):code s=guest_table ->
(forall x args b ls rt c,reached finish_body s c x ->calls_here c(strlit "set_code")args ->Qz1d0.entry_call x(strlit "set_code")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->
cheap_destroys finish_body s.
Proof.
intros C All;refine(cheap_through [strlit "set_code"](cut_before finish_reach)finish_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
End Qz40f9.

Module Qz40fa.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
(** * Entries of destroy_storage inside increment_nonce *)
Import Qz1029 Qz30f Qz483 Qz487 Qz1e.
(** * An outcome that no handler catches ends the whole body *)
Fixpoint plain_calls (p:prog 64):bool:=match p with
|Seq a b|If _ a b=>plain_calls a &&plain_calls b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>plain_calls b
|Call (Some(_,Some _)) _ _=>false
|_=>true end.






(** A call that is made in a body without handlers returns, or raises [EvmErr], when the body does. *)
End Qz40fa.

Module Qz40fb.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz248 Qz3bd6 Qz403f Qz40c7 Qz40c6 Qz40c8 Qz40fa Qz95a.
Import Qz1029 Qz30f Qz483 Qz487 Qz1e Qzf Qz33d.
Open Scope N_scope.
Import lemmas.
Import Qz12c Qzd9f Qzb Qza0.
Open Scope N_scope.
(** * Down the only path to a marked phrase, with the outcome of the body *)
Lemma call_marked f c args:calls_here c f args ->invokes f c=true.
Proof. intro H;destruct c;cbn in H;try contradiction;destruct H as[-> _];apply bool_decide_spec;reflexivity. Qed.
Lemma run_code {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->code s=guest_table ->code t=guest_table.
Proof. intros E C;rewrite<-C;exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ E)))))))). Qed.
Section Down.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma outside_run p (s:state 64 F) q u:code s=guest_table ->excludes_site mark allowed p=true ->mark q=true ->reached p s q u ->False.
Proof. intros C X Q R;pose proof(excluded_reach mark allowed closed p s q u C X R);congruence. Qed.
Lemma down_dec v sh e b (s:state 64 F) q u:mark(Dec v sh e b)=false ->mark q=true ->reached(Dec v sh e b)s q u ->
exists val,eval s e=Some val /\reached b(set_var v val s)q u /\fst(evaluate(Dec v sh e b,s))=fst(evaluate(b,set_var v val s)) /\reached(Dec v sh e b)s b(set_var v val s).
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[congruence|].
inversion E;subst.
match goal with H:eval s e=Some ?v0 |-_=>rename v0 into val;rename H into Ev end;exists val;split;[exact Ev|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Ev;rewrite(proj2(bool_decide_spec _)eq_refl).
match goal with |-_=fst(evaluate(?p,_))=>destruct(evaluate(p,set_var v val s))as[r0 t0]eqn:Run;change(evaluate(p,set_locals(locals s |+(v,val))s)=(r0,t0))in Run end.
rewrite Run;reflexivity.
Qed.
Lemma down_seq a b (s:state 64 F) q u:reached(Seq a b)s q u ->code s=guest_table ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->
exists m,evaluate(a,s)=(None,m) /\reached b m q u /\fst(evaluate(Seq a b,s))=fst(evaluate(b,m)).
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m & Run & In)];[destruct(outside_run _ _ _ _ C X Q In)|].
exists m;split;[exact Run|split;[exact In|]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Run.
assert(Fix:fix_clock s(None,m)=(None,m))by(rewrite<-Run;apply fix_clock_evaluate);rewrite Fix;reflexivity.
Qed.
Lemma down_left a b (s:state 64 F) q u:reached(Seq a b)s q u ->code s=guest_table ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed b=true ->reached a s q u.
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m & Run & In)];[exact In|].
destruct(outside_run b m _ _(run_code _ _ _ _ Run C)X Q In).
Qed.
Lemma down_call key sh f args b (s:state 64 F) q u:reached(DecCall key sh f args b)s q u ->code s=guest_table ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->
exists val m,reached b(set_var key val(set_locals(locals s)m))q u /\code m=guest_table /\fst(evaluate(DecCall key sh f args b,s))=fst(evaluate(b,set_var key val(set_locals(locals s)m))).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body & ls & rt & En & In)|(body & ls & rt & val & m & En & Run & S1 & S2 & In)].
- destruct(outside_run body(set_locals ls(dec_clock s))_ _ C(excluded_body mark allowed closed s f args body ls rt C En A)Q In).
- exists val,m;split;[exact In|split;[exact(run_code _ _ _ _ Run C)|]].
destruct En as(vs & Args & Lookup & Nonzero).
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate,Run.
rewrite(proj2(bool_decide_spec _)S1),(proj2(bool_decide_spec _)S2).
match goal with |-_=fst ?e'=>destruct e' as[r0 t0]eqn:Last end.
reflexivity.
Qed.
Lemma down_if e a b (s:state 64 F) q u:mark(If e a b)=false ->mark q=true ->reached(If e a b)s q u ->
exists w,eval s e=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s q u /\
fst(evaluate(If e a b,s))=fst(evaluate(if negb(bool_decide(w=n2w 0))then a else b,s)) /\reached(If e a b)s(if negb(bool_decide(w=n2w 0))then a else b)s.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[congruence|].
inversion E;subst;eexists;split;[eassumption|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];match goal with H:eval _ e=_ |-_=>rewrite H;cbn[ValWord];destruct(negb _);reflexivity end.
Qed.
Lemma down_handled dst tag key h f args (s:state 64 F) q u:reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s q u ->
code s=guest_table ->mark(panLang.Call(Some(dst,Some(tag,(key,h))))f args)=false ->mark q=true ->excludes_site mark allowed h=true ->
exists body ls rt,Qz1d0.entry_call s f args body ls rt /\reached body(set_locals ls(dec_clock s))q u /\reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s body(set_locals ls(dec_clock s)).
Proof.
intros R C N Q X;destruct(reached_step _ _ _ _ R)as[[-> _]|(p1 & s1 & E & Later)];[congruence|].
inversion E;subst;[do 3 eexists;split;[eassumption|split;[exact Later|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]|].
match goal with H:evaluate(_,_)=(Some(Exception _ _),_) |-_=>pose proof(run_code _ _ _ _ H C)as Cu end.
refine(match outside_run _ _ _ _ _ X Q Later with end);exact Cu.
Qed.
End Down.




(** * set_code is the last work of create_finish *)
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation setter:=(function_body guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Definition create_family:=Eval vm_compute in family_of create_body.
Example create_family_checked:forallb(excluded_entry code_call(in_list create_family))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Example setter_allowed:in_list create_family(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
End Qz40fb.

Module Qz40fc.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz248 Qz3bd6 Qz403f Qz40c7 Qz40c6 Qz40c8 Qz40fa Qz95a.
Import Qz1029 Qz30f Qz483 Qz487 Qz1e Qzf Qz33d.
Open Scope N_scope.
Import lemmas.
Import Qz12c Qzd9f Qzb Qza0.
Open Scope N_scope.
Import Qz40fb.
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Lemma slot_here {F}k w(s:state 64 F):has_word(set_var k(ValWord w)s)k w.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma slot_next {F}k x v w(s:state 64 F):k<>x ->has_word s x w ->has_word(set_var k v s)x w.
Proof. intros N H;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Ltac slot:=repeat first[eassumption|apply slot_here|apply slot_next;[discriminate|]].
(** * From finish_child to the installation of the code *)
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Definition finish_family:=Eval vm_compute in family_of finish_code.
Definition no_create f:=in_list finish_family f &&negb(bool_decide(f=strlit "create_finish")).
Example no_create_checked:forallb(excluded_entry code_call no_create)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma loaded_word {F}(s:state 64 F)x base off val:eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some val ->has_word s x base ->
exists w,val=ValWord w /\gas_cell s base off=panSem.Word w.
Proof.
intros E H.
assert(A:eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w)).
{ exact(Qzb.increment_eval s x base (n2w off) H). }
assert(W:exists w,val=ValWord w).
{ cbn[eval]in E;change(match eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])with Some(Val(Word w0))=>mem_load One w0(memaddrs s)(memory s)|_=>None end=Some val)in E||idtac.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as <-;match goal with |-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w & ->);exists w;split;[reflexivity|exact(read_cell_word s _ _ _ A E)].
Qed.
Lemma cmp_equal {F}(s:state 64 F)e k w:eval s(panLang.Cmp asm.Equal e(panLang.Const k))=Some(ValWord w) ->
exists x,eval s e=Some(ValWord x) /\w=if bool_decide(x=k)then n2w 1 else n2w 0.
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[val|]eqn:V;[|discriminate E].
destruct val as[m| |];try discriminate E;destruct m as[x].
exists x;split;[reflexivity|];injection E as <-;try reflexivity;unfold asm.word_cmp;cbn;reflexivity.
Qed.
Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Definition first_part:prog 64:=match finish_code with
Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a _))))))))))) =>a|_=>panLang.Skip end.
End Qz40fc.

Module Qz40fd.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz248 Qz3bd6 Qz403f Qz40c7 Qz40c6 Qz40c8 Qz40fa Qz95a.
Import Qz1029 Qz30f Qz483 Qz487 Qz1e Qzf Qz33d.
Open Scope N_scope.
Import lemmas.
Import Qz12c Qzd9f Qzb Qza0.
Open Scope N_scope.
Import Qz40fb.
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Import Qz40fc.
Local Abbreviation finish_code:=(function_body guestFn_finish_child).




(** What holds at the call of [create_finish] that leads to the code *)
End Qz40fd.

Module Qz40fe.
Import Qz31d4 Qz3169.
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
Import extra.
Import alist.
Import Qzd80 Qz18b7 Qz80b Qz21ff Qz251e Qz1a70 Qz1a82 Qz2465 Qz2530 Qz2466 Qzd77 Qz12c Qzd Qzb Qz170b Qzd6c Qz428 Qz1e Qz2ef Qz1d0 Qza14 Qza0 Qz31cf Qz1a8b Qz32d7 Qz31d5 Qz3077 Qz30e6 Qz18d2 Qz1e3 Qzd81 Qzf Qz819 Qz1ea1 Qzdfe Qz18b3.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Import words alignment.

Import Qz1ea0 Qz1ea2 Qz953 Qz314 Qz1ea5 Qzb1 Qz1dd Qz754 Qza0 Qz822 Qz1ea3 Qz1ea1 Qz1a0 Qz1194 Qzc7.
Import Qz307d Qz3169.
Import Qz3078 Qz1a70.
Import Qz3081 Qz22cc Qz1eda Qza01.
Import Qz3083 Qz190f Qz2ef.
Import Qzd80 Qz80b Qz12c Qzd Qzb Qz33d Qz45e Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza14 Qz1ea9 Qz3085 Qz3077 Qz1ba7 Qz1e3 Qzd81 Qzf Qz819 Qz15 Qzdfe Qz18b3 Qz9b.
Import Qz32d2 Qz32d3 Qz32d4 Qz32d6 Qz32d8 Qz31d5 Qz30e6 Qz2172 Qzd77 Qz130e Qz7ca Qzd6c Qz1518 Qze13.
Import SourceAllocation.
Import SourceSemantics.
Import Qz26 Qz257 Qz33a1 Qz3bd1 Qz9b0 Qz1149 Qz10f9 Qz342 Qz248 Qz3bd6 Qz2530 Qz9af Qz307e.
Import Qz1197.
Import Qz2448.
Import Qz403f Qz40c6 Qz40c8 Qz40d8 Qz40f9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition scratchStart:N:=2952790016.
(** * Every entry of destroy_storage inside set_code *)
Local Abbreviation root:=(function_body guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation guard_step:=(If code_cache_guard code_slice_install panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
(** ** The part before the account is read *)
Section Middle.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached set_code_updates s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Lemma setter_middle u:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(guard_step,s)=(None,u) ->P s ->P u.
Proof.
intros Ts Hash Code Len Test Ps.
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run guard_step account_step s))as Guard.
destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached set_code_updates s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(change(scratchStart<=w2n a0)in A0;lia)) Ps) Ev).
Qed.
End Middle.
(** ** The only way to the destructions *)
Definition updates_mark(p:prog 64):bool:=same_digest p set_code_updates.
Definition code_reach:=Eval vm_compute in family_of root.
Example updates_shape:set_code_updates=Seq guard_step account_step.
Proof. reflexivity. Qed.
Example code_cut_checked:
forallb(cut_entry updates_mark destroy_mark(cut_before code_reach))(functions guestAst)=true /\
before_cut updates_mark destroy_mark(cut_before code_reach)root=true /\
before_cut updates_mark destroy_mark(cut_before code_reach)(function_body guestFn_destroy_storage)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example code_selected:guest_sites updates_mark root=[set_code_updates;set_code_updates].
Proof. vm_compute;reflexivity. Qed.
Example updates_separate:forallb(excluded_entry updates_mark(in_list code_reach))(functions guestAst)=true /\
forallb(fun f=>membc f code_reach)(Qz125c.callees root)=true /\
forallb(fun g=>forallb(fun f=>membc f code_reach)(Qz125c.callees(Qz125c.bodyof g)))code_reach=true /\
forallb(separated updates_mark(in_list code_reach))(Qz125c.subs root)=true /\
forallb(fun g=>forallb(separated updates_mark(in_list code_reach))(Qz125c.subs(Qz125c.bodyof g)))code_reach=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example updates_marked:updates_mark set_code_updates=true.
Proof. vm_compute;reflexivity. Qed.


Example guard_checked:forallb(excluded_entry destroy_mark(cut_before code_reach))(functions guestAst)=true /\excludes_site destroy_mark(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example code_hash_checked:forallb(fun d=>negb(cut_before code_reach(fst d))||keeps_key (strlit "empty_code_hash")(cut_before code_reach)(fst(snd(snd d))))(functions guestAst)=true /\keeps_key (strlit "empty_code_hash")(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example route_marks:destroy_mark(Seq guard_step account_step)=false /\destroy_mark(function_body guestFn_destroy_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Section TrackCache.
Context (cacheTag:storage_pin).


End TrackCache.
End Qz40fe.

Module Qz40ff.
Import Qz31d4 Qz3169.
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
Import extra.
Import alist.
Import Qzd80 Qz18b7 Qz80b Qz21ff Qz251e Qz1a70 Qz1a82 Qz2465 Qz2530 Qz2466 Qzd77 Qz12c Qzd Qzb Qz170b Qzd6c Qz428 Qz1e Qz2ef Qz1d0 Qza14 Qza0 Qz31cf Qz1a8b Qz32d7 Qz31d5 Qz3077 Qz30e6 Qz18d2 Qz1e3 Qzd81 Qzf Qz819 Qz1ea1 Qzdfe Qz18b3.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Import words alignment.

Import Qz1ea0 Qz1ea2 Qz953 Qz314 Qz1ea5 Qzb1 Qz1dd Qz754 Qza0 Qz822 Qz1ea3 Qz1ea1 Qz1a0 Qz1194 Qzc7.
Import Qz307d Qz3169.
Import Qz3078 Qz1a70.
Import Qz3081 Qz22cc Qz1eda Qza01.
Import Qz3083 Qz190f Qz2ef.
Import Qzd80 Qz80b Qz12c Qzd Qzb Qz33d Qz45e Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza14 Qz1ea9 Qz3085 Qz3077 Qz1ba7 Qz1e3 Qzd81 Qzf Qz819 Qz15 Qzdfe Qz18b3 Qz9b.
Import Qz32d2 Qz32d3 Qz32d4 Qz32d6 Qz32d8 Qz31d5 Qz30e6 Qz2172 Qzd77 Qz130e Qz7ca Qzd6c Qz1518 Qze13.
Import SourceAllocation.
Import SourceSemantics.
Import Qz26 Qz257 Qz33a1 Qz3bd1 Qz9b0 Qz1149 Qz10f9 Qz342 Qz248 Qz3bd6 Qz2530 Qz9af Qz307e.
Import Qz1197.
Import Qz2448.
Import Qz12dc.
Import Qz403f Qz40c6 Qz40c8 Qz40d8 Qz40f9.
Import Qz31d4 Qz3169.
Import Qz1a70 Qz1d89 Qz218e Qzd77 Qz12c Qzd Qzb Qz96 Qz1b23 Qzd6c Qz1e Qz1ac2 Qz1d0 Qz1a8b Qz30e6 Qz31ca Qzf Qzdfe Qz18b3 Qz9b.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Import Qz2521 Qz2482 Qz251e Qz95a Qza14 Qz2ea4 Qz483 Qz487 Qz1029 Qz30f Qz33d Qzd9f Qz136 Qz31d5.
Import Qz40c7 Qz40fa Qz40fb Qz40fc Qz40fd Qz40fe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation setter:=(function_body guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
(** * Every entry of destroy_storage inside finish_child *)
(** ** The locals of set_code *)
Example hash_name_kept:forallb(fun d=>negb(in_list code_reach(fst d))||keeps_key (strlit "empty_code_hash")(in_list code_reach)(fst(snd(snd d))))(functions guestAst)=true /\keeps_key (strlit "empty_code_hash")(in_list code_reach)setter=true.
Proof. vm_compute;split;reflexivity. Qed.


Example updates_inside:excludes_site updates_mark(in_list code_reach)(If code_cache_guard code_slice_install panLang.Skip)=true /\excludes_site updates_mark(in_list code_reach)(writer_body code_rest)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition after_alloc:prog 64:=match setter with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition after_hash:prog 64:=match after_alloc with Seq _ b=>b|_=>panLang.Skip end.
Example updates_later:updates_mark setter=false /\updates_mark after_alloc=false /\updates_mark after_hash=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma setter_shaped {F}(e u:state 64 F):code e=guest_table ->FLOOKUP(locals e)(strlit "amount")=None ->
(forall v,FLOOKUP(globals e)(strlit "empty_code_hash")=Some v ->shape_of v=One) ->reached setter e set_code_updates u ->amount_shaped u.
Proof.
intros C NoAmount Hash R.
pose proof(reached_keeps_key _ _ (proj1 hash_name_kept)setter e _ u C(proj2 hash_name_kept)R)as(_ & Keep).
destruct(step_call _ _ _ _ _ e updates_mark _ u(proj1 updates_later)updates_marked R)as[(b & ls & rt & En & In)|(b & ls & rt & hv & m & En & Run & Sh & _ & R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(excluded_body _ _(proj1 updates_separate)e _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(run_code _ _ _ _ Run C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ u R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(m2 & Hashed & R2 & _).
assert(C2:code m2=guest_table)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(down_call updates_mark _(proj1 updates_separate)_ _ _ _ _ _ _ u R2 C2(proj2(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(ev & m3 & R3 & C3 & _).
match type of R3 with reached _ ?st _ _=>assert(u=st)as Same end.
{ destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1 & s1 & E & Later)];[exact E|exfalso].
change(child_run(Seq(If code_cache_guard code_slice_install panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")ev(set_locals(locals m2)m3))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later). }
assert(L1:FLOOKUP(locals m2)(strlit "amount")=None /\FLOOKUP(locals m2)(strlit "h")=Some hv).
{ match type of Hashed with evaluate(?q,?st)=_=>
pose proof(frame_slot_sound(strlit "amount")q eq_refl _ _ _ Hashed Logic.I)as A1;pose proof(frame_slot_sound(strlit "h")q eq_refl _ _ _ Hashed Logic.I)as A2 end.
rewrite A1,A2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact NoAmount|reflexivity]. }
split;[|split].
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "amount")=Some v)in V;rewrite(proj1 L1)in V;discriminate V.
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "h")=Some v)in V;rewrite(proj2 L1)in V;injection V as <-;exact Sh.
- intros v V;rewrite Keep in V;exact(Hash v V).
Qed.
(** ** set_code is entered once, and only lexically inside create_finish *)
Definition setter_mark(p:prog 64):bool:=same_digest p setter.


Definition no_setter f:=in_list finish_family f &&negb(bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code")).








Lemma excluded_inside {F} mark allow root(h:state 64 F) c x:forallb(excluded_entry mark allow)(functions guestAst)=true ->code h=guest_table ->
excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(exclusion_step mark allow Table p s q u(path_code _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->calls_here c f args ->allow f=true.
Proof.
destruct c;cbn[calls_here excludes_site];try contradiction;intros Ok [<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.


Section TrackCache.
Context (cacheTag:storage_pin).


End TrackCache.
End Qz40ff.
