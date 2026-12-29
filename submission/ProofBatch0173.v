From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0014 ProofBatch0017 ProofBatch0007 ProofBatch0018 ProofBatch0001 ProofBatch0002 ProofBatch0120 ProofBatch0119 ProofBatch0155 ProofBatch0170 ProofBatch0156 ProofBatch0043 ProofBatch0019 ProofBatch0005 ProofBatch0034 ProofBatch0044 ProofBatch0172 ProofBatch0049 ProofBatch0024 ProofBatch0075 ProofBatch0013 ProofBatch0035 ProofBatch0060 ProofBatch0158 ProofBatch0053 ProofBatch0021 ProofBatch0003 ProofBatch0041 ProofBatch0015 ProofBatch0042 ProofBatch0029 ProofBatch0047 ProofBatch0012 ProofBatch0032 ProofBatch0039 ProofBatch0011 ProofBatch0031 ProofBatch0040 ProofBatch0028 ProofBatch0037 ProofBatch0023 ProofBatch0036 ProofBatch0139 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0045 ProofBatch0026 ProofBatch0022 ProofBatch0025 ProofBatch0046 ProofBatch0038 ProofBatch0052 ProofBatch0078 ProofBatch0073 ProofBatch0074 ProofBatch0054 ProofBatch0069 ProofBatch0068 ProofBatch0070 ProofBatch0055 ProofBatch0065 ProofBatch0125 ProofBatch0051 ProofBatch0020 ProofBatch0061 ProofBatch0067 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0138 ProofBatch0134 ProofBatch0062 ProofBatch0129 ProofBatch0080 ProofBatch0126 ProofBatch0106 ProofBatch0146 ProofBatch0111 ProofBatch0082 ProofBatch0095 ProofBatch0140 ProofBatch0057 ProofBatch0063 ProofBatch0089 ProofBatch0085 ProofBatch0090 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0127 ProofBatch0056 ProofBatch0102 ProofBatch0092 ProofBatch0131 ProofBatch0132 ProofBatch0103 ProofBatch0104 ProofBatch0077 ProofBatch0072 ProofBatch0105 ProofBatch0112 ProofBatch0087 ProofBatch0148 ProofBatch0151 ProofBatch0153 ProofBatch0161 ProofBatch0160 ProofBatch0008 ProofBatch0159 ProofBatch0128 ProofBatch0097 ProofBatch0099 ProofBatch0096 ProofBatch0100 ProofBatch0121 ProofBatch0147 ProofBatch0157 ProofBatch0152 ProofBatch0145 ProofBatch0130 ProofBatch0169 ProofBatch0150 ProofBatch0084 ProofBatch0166 ProofBatch0165 ProofBatch0164 ProofBatch0116 ProofBatch0118 ProofBatch0113 ProofBatch0091 ProofBatch0142 ProofBatch0117 ProofBatch0088 ProofBatch0050 ProofBatch0144 ProofBatch0081 ProofBatch0030 ProofBatch0009 ProofBatch0083 ProofBatch0163 ProofBatch0066 ProofBatch0058 ProofBatch0123 ProofBatch0122 ProofBatch0086 ProofBatch0135 ProofBatch0162 ProofBatch0136 ProofBatch0124 ProofBatch0071 ProofBatch0101 ProofBatch0107 ProofBatch0168 ProofBatch0033 ProofBatch0079 ProofBatch0133 ProofBatch0149.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Lia Relations ZArith List FunctionalExtensionality Logic.FunctionalExtensionality.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From InitE Require Parameters.

Module Qdu7.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB Qdoe QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau Qde Qcn Qfm Qdoh QdtQ QdtR Qdoi QdtS QdtU QdtV QaRv QdtW QdtX QdtY Qdtc Qdtb Qab QVf Qka Qaa Qdtd Qdte Qdtt Qdtu Qdtx Qdty.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price(row_fee YlpR).
Lemma trie_price_checked:ridge_work set_price root_price(row_fee YlpR)=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _ Yc3 live_inputs)) (YaA _ _ Ylpl(YaA _ _ sharp_set sharp_root)))).
intros input ctxt s0 k((D&Facts&Live)&Setter&U&R).
refine(ridge_trie_budget _ _ _ _ _ _ _ U R). all:unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
all:pose proof(Yae _ _ _ D)as B.
- exact(Ylpo _ _ M B(Ylpm _ _ _ _ _ D Setter)).
-
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(Un&P).
intros st At;split;[exact(YliE _ _ 0 M B Un P(N.le_0_l _)At)|exact(Live st At)]. Qed.


Definition header_layers:=(strlit "compute_requests_hash",Qdsb.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.

Lemma payload_env:Y2C header_layers.
Proof.
refine(YNg _ _ _ _ _ _ _ QdLL.requests_decl(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Qdsb.requests_hash_work _). }
refine(YNg _ _ _ _ _ _ _ requests_known(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(YkXn _ _ _ _(YkXt _)requests_checked). }
refine(YNg _ _ _ _ _ _ _ Ykrb(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Ykra _). }
exact(YNg _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.






Definition Ylq3:=Qdu1.enc_table|+ (strlit "block_rlp_length",Qdu6.length_price).
Lemma Ylq4 F:@Yds F(YaX Ylq3).
Proof.
refine(YmM _ _ _ _ _ _(Qdu1.Ylpq F)_(Qdu6.Ylq2 F)).
vm_compute;reflexivity.
Qed.
Definition Ylq5 f:=if bool_decide(f=strlit "block_rlp_length")then YaX Ylq3 f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using YlpF Ylq5(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YlpF Ylq5(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)payload_env)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(Un&P).
set(body0:=Yh guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:YiY body0 start Ylq5).
{ intros f ps p sh n Decl;unfold Ylq5;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply Yfi;exact(Ylq4 _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QdLL.requests_decl in Decl;injection Decl as _<- _.
intros en r t j Path Me.
destruct(Y2O _ _ _ no_hash _ _ YlpJ start en _(proj1 Mh)Path hash_marked)as(v&V&Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(Yn _ _ _ _ _ _ AtH Rv)as Full.
destruct(YlpP _ v 0 M B Un P(N.le_0_l _)Full)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(YlpG en Me(YlpQ v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(Yn _ _ _ _ _ _ AtH At)). }
refine(YWx _ _ _ _ Prices _ _ _ payload_checked start out fin cost(reached_root _ _)Mh).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(YlpE _ st 0 M B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ AtH At))as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.


Print payload_price.
End Qdu7.

Module Qdu8.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ykz "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)YiK=[(YaV,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known YiK.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Yb2 QG.entry_call start YaV n ->
region_quote(from_beacon n)silent block_known YiK=Some k ->Yb2 QG.entry_call start YiK k.
Proof.
intros R Q;refine(Y5W(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ YiK k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfi QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply YUJ;rewrite one_cut;intros q m[E|[]];injection E as<- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Theorem Ylq6(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->Yb2 root start YyY bloom_call_price ->
YanT root start cost ->forall p n,
region_quote bloom_marks silent(known_env cost)p=Some n ->Yb2 root start p n.
Proof.
intros root M Bloom Calls p0 n0 Quote.
refine(Y5W bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDv q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yc5 YDv _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qdu8.

Module Qdu9.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Import Qdsc Qfp Qb0 Qb5 Qdw Qlh Qdu8 QdNY.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else ordinary c p
|_=>ordinary c p end.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
|O,_=>ordinary c p
|Datatypes.S j,Seq(While _ _)q=>YjB 1(Yp7(Some b)(pool c a b d j q))
|Datatypes.S j,Seq l q=>YjB 1(Yp7(item c a d l)(pool c a b d j q))
|Datatypes.S j,Dec _ _ _ q=>YjB(YI p)(pool c a b d j q)
|_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 QG.entry_call start YyY bloom_call_price.
Hypothesis Calls:YanT QG.entry_call start c.
Hypothesis Sys:Yb7 C QG.entry_call start YsD a.
Hypothesis Req:Yb7 C QG.entry_call start request_program d.
Hypothesis Tx:Yb7 C QG.entry_call start Yek b.
Definition enough p v:=forall n,v=Some n ->Yb7 C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YzW;[exact Fl|exact(Ylq6 start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YsD,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Lemma seq_ok l q x y:enough l x ->enough q y ->enough(Seq l q)(YjB 1(Yp7 x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->enough q(pool c a b d j q)->enough(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:enough q(pool c a b d j q)->enough(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma Ylq7 p:floor_ok p=true ->enough p(pool c a b d O p).
Proof. intro F;destruct p;exact(ordinary_ok _ F). Qed.
Lemma pool_loop q j:enough q(pool c a b d j q) ->enough(Seq Yek q)(pool c a b d(Datatypes.S j) (Seq Yek q)).
Proof. intro Q;refine(seq_ok Yek q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Local Opaque pool enough.
Theorem pool_ok:enough YaV(pool c a b d 15%nat YaV).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply Ylq7;vm_compute;reflexivity.
Qed.
End Block.
End Qdu9.

Module QduA.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qa3f Qzl Qgq Qa4v Qsj Qyz QGq Qb0 Qwc Qw8 Qij QeM QeO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qlh.
Definition combined(p:prices)block:=p Attempt+p Init+p Header+block.


Definition Ylq8(p:prices)n:=covered_starts(fun _ _ s0 k=>
YanT QG.entry_call(set_clock k s0)(Y0B p) ->
Yb2 QG.entry_call(set_clock k s0)YiK n).
End QduA.

Module QduB.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import QdMp Qeg QdMq QbW Qjd QaP QdY Qds Qat QaE.
Local Abbreviation row:=Qag8.bloom_log_row.
Local Abbreviation rows:=Qag8.bloom_rows.

Import QdMr QGz Qc9 QmH QxA QKP QdLA QdLP QhI.
Definition clear_bloom:=YFg(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Ycm F YI clear_bloom 1000000.
Proof.
refine(Ytw F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YFg,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YWb;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Ycm F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Ytw F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qcpu.
Lemma count_by_budget {F}(s:state 64 F)logs:
64*Ynd s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YOt.
generalize(YoE s logs)as d;intro d.
generalize(Ynd s logs)as n;intro n.
rewrite<-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold Yj9e;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
YRm s hp out st pad front ->Ya s(strlit "logs")logs ->YDK s logs(Yr6 front out) ->
receipt_budget s logs<=w2n Yz ->
Qc9.YbL s(Yh guestFn_logs_bloom)56000000000000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=56000000000000000000-2000000).
assert(Q:Qc9.YbL s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzh;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,Yr6 front out a ->memory u a=memory s a).
{ intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(Y1j s u _ _ Data Preserve)as(Layout&Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yz)with 2952790016 in Budget.
apply YVP;intros n Nv p Pv i[= <-].
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd u _ _(n2w 8)Lu)(Qbz.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd d _ _(n2w 0)Ld)(Qbz.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoE u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoE u logs))d)).
assert(Init:row_inv head hp out st pad front logs(Ynd u logs)(Ynd u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb4 u st pad front)by(unfold Yb4;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynd;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzh rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QduB.

Module QduC.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import Qa2 QJ Qaw QagZ Qaga.

Import QdMo QduB QdMp Qc9.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qc9.YbL(set_locals ls(dec_clock en))p 56000000000000000000.
Import Qcpu.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YDK s logs(Yr6 front buf) ->
receipt_budget s logs<=w2n Yz ->
lreach(YdWb g yes no)s YdWa en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(Yki9 s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)
as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkiA _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb4 en st pad front)by(unfold Yb4 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qc9.YbL ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all:destruct(Y1j s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &Same).
2:rewrite Same;exact Budget.
assert(Shift:forall a,Yr6 front buf a ->Yr6 front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3c in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QduC.

Module QduD.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY.

Import Qcq4 Qagb Qcq0 Qcpu Qcpx Qcq5 QdMo QduC Qa2.

Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
Ya s(strlit "logs")logs ->YDK s logs(Yr6 front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no)s YdWa t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qel.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qel.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjAD s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUK "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qel.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qel.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YYR(loc "cumulative_gas"),v)=(None,y))by(exact(YdWg _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEJ v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybk(strlit "start")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb4 y st pad front)by(unfold Yb4;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybk(strlit "logs")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Yr6 front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3c in Free;rewrite Area by lia;apply W;lia. }
destruct(Y1j s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QduD.

Module QduE.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY Qagb Qbg QsP.

Import QT6 Qcq5 Qcq0 Qcpu Qcq4 Qcpx.

Import QdMo QduC QduD Qa2 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "logs")logs ->YDK s logs(Yr6 front hp) ->
lreach(Yh guestFn_encode_receipt)s YdWa t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qel.YmY _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1j s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(Yj9q entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdWi=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdWi;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(Yki9 b t(strlit "buf")YdWi _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb4 c st pad front)by(unfold Yb4 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybd _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybd _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdWj "succeeded")(YdWj "tx_type")YdWk YdWl)head YdWa t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Yr6 front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1j s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QduE.

Module QduF.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.

Import QcqC QdMn QduE QduC.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:
mapped s ->YjA(Yks(w2n out+96))s ->YdW5 s out ->
reached Yb0 s(Yh guestFn_encode_receipt)en ->
YjAh en ->
forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->
Qc9.YbL t(Yh guestFn_logs_bloom)56000000000000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdX7 s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdX6 s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yki8 en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QduF.

Module QduG.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QAP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4n.

Import QAp Qzh.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiE(w2n(p-(d+n2w 9))%w)|_=>800 end.
Definition Ylq9(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=
match vs,v with
|[panSem.Val(Word d);panSem.Val(Word p)],panSem.Val(Word x)=>
exists h:word 64,1<=w2n h/\w2n h<=9/\ x=(h+(p-(d+n2w 9)))%w
|_,_=>False end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps Ylq9).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(YkRn F)|exact(Y9Q F)|exact(YkRt F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiE ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|cbn[Ylq9];eexists;split;[|split;[|reflexivity]];unfold YGY in*;lia]].

Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsC(w2n n)|_=>0 end)YOQ);(strlit "rlp_finish_list",priced finish_steps Ylq9)].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(YkRx F)|exact(finish_list_spec F)]. Qed.

Lemma pushed_end(d p h:word 64):
((d+(h+(p-(d+n2w 9))))+n2w 9)%w=(p+h)%w.
Proof.
rewrite(WORD_ADD_COMM d), <-!WORD_ADD_ASSOC,WORD_SUB_ADD,WORD_ADD_COMM. reflexivity.
Qed.
Lemma YlqA(d p h:word 64):
9<=w2n(d+n2w 9)%w/\ w2n(d+n2w 9)%w<=w2n p ->w2n p<=YcP+100 ->1<=w2n h ->w2n h<=9 ->
w2n(d+(h+(p-(d+n2w 9))))%w+9=w2n p+w2n h.
Proof.
intros A B C D.
destruct(YkPJ(d+(h+(p-(d+n2w 9))))%w(n2w 9))as[E|E];
rewrite pushed_end,sum_value, (Y3a 9)in E by(unfold wrap,YcP in*;lia).
- lia.
- destruct(YkPJ d(n2w 9))as[L|L];rewrite(Y3a 9)in L by(unfold wrap;lia).
+unfold YcP,wrap in*;pose proof(Ymu(d+(h+(p-(d+n2w 9))))%w);unfold wrap in*;lia.
+unfold YcP,wrap in*;pose proof(Ymu(d+(h+(p-(d+n2w 9))))%w);unfold wrap in*;lia.
Qed.
End QduG.

Module QduH.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QAP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4n.

Import QAp Qzh QduG.
Definition enc_price:N:=60000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000*i+200*N.min(w2n(q+n2w 9)%w) (YcP+200).
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,
l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=YcP+100/\w2n r+9<=w2n t/\b+100*w2n r<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh YgZ str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body
ZIP map List.map fst snd List.app rev List.rev YkP2 YdzF priced returns Ygo pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with|- _/\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:YiE n<=1000000000000.
Proof. unfold YiE,Yi7;lia. Qed.
Lemma short_string n:YsC n<=1000000000000.
Proof. unfold YsC,Yi7;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with|- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with|- 800+YiE ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=
unfold after,enc_price,YcP in*;
repeat match goal with
|H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H
|H:?c<=YsC ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H
end;
repeat match goal with
|H:?c<=1100000000000|- _=>revert H
|H:?c<=1000000000000|- _=>revert H
end;
clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Ycm F YI(Yh guestFn_encode_logs)enc_price.
Proof.
refine(Ytw F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(YgO w(lg+n2w 0)%w) (YgO w(lg+n2w 8)%w);intros p n.
apply(Yfk(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i&q&In& -> &Pay);reduce;pose proof(Y7k _ _ In)as Top;unfold Yi7 in Top.
assert(Rest:a<=46000000000000)by(unfold YcP in*;lia).
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in*;
try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsC,Yi7 in*;lia].
values.
match goal with|- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(YkPN T m p l w a kx kb kn kr eq_refl _)end.
match goal with|- context[Seq(While _ _) ?q] =>set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsC,Yi7 in*;lia].
change(w2n(n2w 20:word 64))with 20 in*.
cbn[YOQ]in H3.
destruct H3 as(L&_&_&Hi&Fit).
apply(Yfk(topics_state p n lg d i q(YgO u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(YgO w' (YgO u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,YcP in*;lia.
- pose proof(Y3a 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap,YcP in*;lia))as Early.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap,YcP in*;lia))as Later.
unfold after,YsC in*;lia. }
intros l v b(j&t&old& -> &Small&Grow&Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,YcP in*;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,YcP,YsC,Yi7 in*;lia].
destruct v0 as[[x]|?|? ?];cbn[YOQ]in H6;try solve[tauto].
destruct H6 as(_&_&Lo&_&Safe).
change(w2n(n2w 32:word 64))with 32 in*.
enc_reduce;split;[apply Hx;unfold after,YcP,enc_price,YsC in*;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,YcP in*;lia).
split;unfold after,YsC in*;lia.
- unfold tail;enc_reduce.
repeat first[progress values|unknown|match goal with|- _/\ _=>split| |- forall _,_=>intro end];
try exact I;
try solve[apply Hx;tail_pay Cost Small Rest Pay].
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
cbn[Ylq9]in H5,H11;destruct H5 as(h&A&B&Eq);destruct H11 as(g&C&Dg&Eg).
cbn[YOQ]in H9;destruct H9 as(_&_&Data&_&Room).
clear - Pay Fit Cost Grow Small H3 H8 H10 A B Eq C Dg Eg Data Room.
unfold YcP in*.
pose proof(Y3a 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap;lia))as E0.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap;lia))as E1.
assert(E2:w2n(q+n2w 9+w0+w1)%w+9=w2n t+w2n h).
{ rewrite Eq;apply YlqA;unfold YcP;lia. }
pose proof(sum_value(q+n2w 9+w0+w1)%w w2 ltac:(unfold wrap;lia))as E3.
rewrite Eg,pushed_end,(sum_value _ g)by(unfold wrap;lia).
cbn[finish_steps panSem.ValWord]in H3,H10.
unfold YiE in H3,H10.
rewrite sub_value in H3,H10 by lia.
unfold after,YsC in*;lia.
Qed.
End QduH.

Module QduI.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk QduF QduH QdN6 QdMh Qld Qrp QEA QbS QkJ QEM Qam Qck Qax Qbk QaT Qao Qaa Qko Qa7 QAV Qbr QdI9.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match Ymv(Yja receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:Ymv(Yja receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qc9.YbL t(Yh guestFn_logs_bloom)56000000000000000000) ->
Yb2 enc en enc receipt_price.
Proof.
intro Bloom;refine(YWv enc en _ 2(YHM enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Yfi,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=YxL f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(YqF enc_header enc_name)(functions guestAst)=true/\forallb(YaG(YhU enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU enc_header(fun _=>false))(fun _=>true)QG.entry_call=true/\enc_header enc=true/\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true/\Ye7 out_mark enc_call calls_no_enc QG.entry_call=true) /\
YeZ out_mark QG.entry_call=[Yeu] /\
(forallb(YaG enc_call later_calls)(functions guestAst)=true/\
forallb(fun p=>excludes_site enc_call later_calls p)(YeZ YIW QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yi ->reached QG.entry_call start enc en ->
exists caller,reached QG.entry_call start Yeu caller/\reached Yb0 caller enc en.
Proof.
intros C At;destruct encoder_checks as((D&P&Top&Hit&Off) & (Closed&Init) &Only&Ex&Tail).
destruct(Yf8 enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)
as(site&v&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> &_);exact N).
assert(Bad:Ye7 out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> &_).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yfm _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q&u&Cut&Ru&Way).
pose proof(Yc5 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YP _ _ C _ _ Ru)as Cu.
destruct(YkCx YIW _ _ _ _ Way)as[(site1&R1&K1)|(m&t&Mm&R1&R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(QiA.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(Yn _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc5 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaT enc_call later_calls Ex _ _ _ _(YP _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:YjF enc receipt_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YkiV Yc3 YfK)));intros input ctxt s0 k(Facts&Callers).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.


Print receipt_price.
End QduI.

Module QduJ.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QN QT Qc2 QG Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D QEM QkJ QbS Qat QQ QJ Qfp Qld.

Import QdMh QdN8 Qq1 Qrp QEA QY4 QZk QdNB QeM Qlh Qoq QbK QJ QK9 QcV QtV QdML QdMb QyV Qfm QeO QaX QxZ Qyj QBZ QCP QXb Q21.
Open Scope N_scope.
Import QUS QNI Qrp QdWs Q4f QdWt QCH Qq1 QY4 Q56 QdXN.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
 

Import Q4t QZ3 QtV QkL QxY.
Definition YlqB:N:=12084783354616.
Lemma YlqC:Ykdk(YaX YlDX) "recover_authority" YlqB=true.
Proof. vm_compute;reflexivity. Qed.
Theorem grant_work F:@Ycm F YI(Yh guestFn_recover_authority)YlqB.
Proof.
refine(Ykdl YlDX "recover_authority" _ _ _ ltac:(vm_compute;reflexivity)YlqC).
unfold YlDX;apply sink_sound;[exact(YkeI F)|].
apply List.Forall_app;exact(conj(YlDW F)(YYo F)).
Qed.
Definition YlqD:=(YkeK YoL) |+ (strlit "recover_authority",YlqB).
Definition YlqE:N:=3132472433735148822218.
Print YlqE.
Lemma marked_checked:YfN(low_rate YlEj YlqD)YlqE=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_at_rate C n:YfN(low_rate C YlqD)n=true ->YklJ ->
covered_starts(fun _ _ s0 k=>Yb7 C QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)n).
Proof.
intros Q O;refine(YbZ _ _ _(YaA _ _ O YlE5));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YbV(Yh guestFn_set_delegation)s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yh guestFn_set_delegation)s C YlqD _ n(Ygh _ _ Q)s(reached_root _ _)).
refine(Qrp.put_given _ _ _(strlit "recover_authority",YlqB) (YkeN _ _ _(YLV(Yh guestFn_set_delegation)s YoL Gm))_).
refine(Yg2 _ _ "recover_authority" _ _ _(Yfi _ _ _ _(grant_work _)));vm_compute;reflexivity.
Qed.
End QduJ.

Module QduK.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QXQ QdOO QdOP QdOQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QdOR QdWQ QdX0 QdWz QJ0 Qgk.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YNb scan_base.
Lemma builder_add d:YNb(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YNb scan_base);unfold YNb.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 tx_rate Yal sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(YktZ Yc3 YfK)
(YaA _ _(YktV Yc3 YfK)(YaA _ _(transaction_delta Yc3 YfK)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yal sys YpV s)in At;change(Yfx tx_rate s YpV(fixed_builder+scan_byte*d)).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YktS sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YME witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(Ykta b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YlA _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QduK.

Module QduL.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QXQ QdOO QdOP QdOQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QdOR QdWQ QdWU QdWT QJ0 Qgk.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YNb scan_base.
Lemma builder_add d:YNb(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YNb scan_base);unfold YNb.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 tx_rate Yal sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(YktZ Yc3 YfK)
(YaA _ _(YktV Yc3 YfK)(YaA _ _(transaction_delta Yc3 YfK)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yal sys YpV s)in At;change(Yfx tx_rate s YpV(fixed_builder+scan_byte*d)).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YktS sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YME witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(Ykta b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YlA _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QduL.

Module QduM.
Import QVt QcXB Qux Qdr QJk.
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
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qlk QdQZ QdQX QdQY Q8b Qcpj Qa7 Qcd Qko.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdQa QdPX QdQW QdQV QdQ9 QcpW.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import Qcpo QcpV QdQb QdQd QdQg QdQf Q3n Q3b Qa2 QcqQ Qcpm Qcph QdQs QdQc Q8w.
Import lemmas.

Import Qao Qcpl Qcb Qan QQn Qag Qau.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yeu caller.
Hypothesis Work:Ya9 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:Yj8w O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached Yb0 caller q x ->lreach Yeu caller q x ->CreditInv x ->
YN q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit/\Yzo start caller credit en/\mapped en/\amount_shaped en/\
exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(Qcpo.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(YbK _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Lex))Here En)as At.
pose proof(YP _ _(proj1 mapped0)_ _(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Lex)))as C.
destruct(Ykyh input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKA O item bs arr tx msg(YyX bo rcs j).
Hypothesis Scratch:Yb4 caller Yc8 Yc7 YG.
Lemma credit_first(x y:S):reached Yb0 caller sender_credit x ->lreach Yeu caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QQn.sender_operand;Yil0 "gra"]).
destruct(Yj86(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YN sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(Yj93 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yae _ _ _ D)Rc Scratch
(fun u a rv w R Qu Au Ku E=>Yj6n O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Ykym create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Ykyk input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yeu caller q x ->
YN q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YWY ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(Yj8z O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YP _ _(proj1 mapped0)_ _ Rc)
(conj(Yj95 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf QdMV QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Import words.
Import Qgu QdPj QdPk QdPl QdPm QdQU QdQC Qb7.
Import finite_map.
Import Q8w QaR QdMk QdMy Qa7 QU QdQh Qd7B Qd1d QuM QY Qac.
Import words.

Import QdQt QUS QdQr Qa8 QdR1 QdQv QdWg QdmN QdQc QdQq QdQs QdQj QUg Qyv.

Import QdmO QbE7 Q3L Qci.
Definition erase_mark(p:prog 64):=Ypv p(Yh guestFn_clear_account_preserving_balance).
Definition YlqF(f:mlstring):=negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"])f).
Definition YlqG(f:mlstring):=negb(bool_decide(f=YSp true)).
Example via_tx:forallb(Ywg[strlit "process_transaction"]erase_mark YlqG)(functions guestAst)=true/\
excludes_site erase_mark YlqG QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(YaG erase_mark YlqF)(functions guestAst)=true/\
forallb(fun q=>negb(erase_mark q))(Qci.subs Yal)=true/\
forallb(fun f=>YlqF f||bool_decide(f=YSp true))(Qci.callees Yal)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlqH:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yh guestFn_clear_account_preserving_balance)e ->cheap_destroys(Yh guestFn_clear_account_preserving_balance)e).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3 Ylg0)).
intros input ctxt s0 k(Facts&Work)e Path.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Mark:erase_mark(Yh guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(YtY[strlit "process_transaction"]erase_mark YlqG(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)
as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcR.YbK _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdHW.Y1n x _ args b ls rt Yal Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed&No&Calls).
destruct(YfWv _ _ _ _ Inside)as[L|(a&z&g&xs&p&ys&sh&L&H&Ent&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qci.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YJU _ _ _ _(Qci.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+pose proof(Yc2 _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(Yeq _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaT _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u(Yn _ _ _ _ _ _ Rest R)).
Qed.
End QduM.

Module QduN.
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
Import QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qrp Q21 QjF QJ QQ QN QT Qaa Qc9.
Open Scope N_scope.
Import QdpE.

Import QcV.


Definition wd_clear:=(strlit "destroy_storage",QTW.Yn7)::(strlit "decode_account_from_leaf",Qdnn.leaf_cost)::Qdgk.decoder_rows.
Definition names_wd:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(Ykdv P)names_wd(YQl P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(YbV root start)P ->YiY root start(YaX(wd_map P)).
Proof.
intro G;unfold wd_map;apply(Ykbe(Ykdv P) (fun w=>YiY root start(YaX w)) (fun w f=>Yke0 root start P w f)).
exact(Y5d root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map QkL.rc(QmM.cost(QkL.known(wd_map P)sharp_rows)Yg4 40 p[]).
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:
List.Forall(YbV root start)P ->wd_cost P p=Some n ->Yb2 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(QmM.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(QmM.Yajj root start Yuj Yg4 YOv Ykdz sharp_rows _ 40 _ o(YYo F) (wd_env_ok _ _ _ G)C).
Qed.
Import QdSE Q55.

Import QduM QTW QdWg Qrp QkJ QEM.
Import ListNotations.
Local Abbreviation Erase:=(Yh guestFn_clear_account_preserving_balance).

Definition ep:=Eval vm_compute in match wd_cost wd_clear Erase with Some x=>x|None=>0 end.
Print ep.
Lemma YlqI:wd_cost wd_clear Erase=Some ep.
Proof. vm_compute;reflexivity. Qed.
Import QUS Qq1 QwV QdMh QdN8 QdLn.
Definition es:=((strlit "clear_account_preserving_balance",ep)::YqS).
Definition live_row:N:=Eval vm_compute in match YMs[] (Yja es)deletion_row with Some n=>n|None=>0 end.
Print live_row.
Lemma YlqJ {F} root(start:state 64 F):
List.Forall(YbV root start)YqS ->
(forall e,reached root start Erase e ->cheap_destroys Erase e) ->
Yb2 root start deletion_row live_row.
Proof.
intros L A.
assert(E:Yb2 root start Erase ep).
{ intros s r t k At M Ev Nt W.
assert(G:List.Forall(YbV Erase s)wd_clear).
{ constructor;[|constructor;[|apply Qdgk.decoder_given]].
intros ps p sh Lookup.
assert(Decl:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite Decl in Lookup;injection Lookup as<- <- <-.
intros u r0 t0 k0 At0 _;exact(A s At u At0 r0 t0 k0).
refine(Qq1.Yg2 Erase s "decode_account_from_leaf" _ _ _(Yfi _ _ _ _(@Qdnn.account_price F))).
vm_compute;reflexivity. }
exact(wd_cost_sound Erase s wd_clear Erase ep G YlqI s r t k(reached_root _ _)M Ev Nt W). }
assert(G:List.Forall(YbV root start)es).
{ constructor;[|exact L]. refine(Yg2 _ _ "clear_account_preserving_balance" Erase ep _ E);vm_compute;reflexivity. }
refine(YWi root start[]_(YHM _ _ _ G) (List.Forall_nil _)_ _ _);vm_compute;reflexivity.
Qed.
End QduN.

Module QduO.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qat QaE Qqo Qaf Qao Qav QgH.

Import QdNT QdNW QdSB QdLn QdL8 QUS Qq1 Qlh Qij QeM QeO Qfm QiJ Qoq Qld QdLm QbE QnM Qbf QaP QaT Qck Qbl QU QdMh QdN8 Qgk Qc7 Qpb Qfp QvA QsD Qab.

Import QdSC QdSD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdSE Q55 QduL QduN QduM.
Definition Ywm:N:=32000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YkYo)deletion_row(Yl2e item_price)live_row YknE.
Lemma del_paid_is:paid_scan(below(strlit "i")YkYo)deletion_row(Yl2e item_price)live_row YknE=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:YjF YGy YFf ->YL7 ->
covered_starts(fun _ _ s0 k=>Yb7 Ywm QG.entry_call(set_clock k s0)QdLn.YkYq del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YkYx(set_clock k s0)YknE))by(refine(YbZ _ _ _(Yknb Yc3 YfK));intros input ctxt s0 k H u R _;exact(H u R)).
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(YkmE A B) (YaA _ _ Dels YlqH)))).
intros input ctxt s0 k(Facts& (L&_) &Count&Live);unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(YHM QG.entry_call(set_clock k s0)YqS L)as E.
rewrite<-del_paid_is;refine(Yl2m _ M Ywm item_price live_row YknE _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl2f rt item_price D Yl2n).
- exact(YlqJ _ _ L Live).
Qed.
End QduO.

Module QduP.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI.
Open Scope N_scope.
Import QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QXQ QdOO QdOP QdOQ.
Open Scope N_scope.
Import QdOR QdWQ QJ0 Qgk QdWz Qdbt QdeH QdeI QdeN QdeM.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition fixed_builder:N:=Eval vm_compute in YNb scan_base.
Lemma builder_add d:YNb(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YNb scan_base);unfold YNb.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 YlSf Yal sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(YktZ Yc3 YfK)
(YaA _ _(YktV Yc3 YfK)(YaA _ _(transaction_delta Yc3 YfK) (YaA _ _ economical_rate YlSU)))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Bound s At Ms Hs.
change(reached Yal sys YpV s)in At;change(Yfx YlSf s YpV(fixed_builder+scan_byte*d)).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YktS sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(Ykta b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta YlSf sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YME witness_rate YlSf x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YlA _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(Yn _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 


End Facts.
Print fixed_builder.
Print scan_base.
End QduP.

Module QduQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O.
 
Theorem YlqK {F}(s u:state 64 F)keys n:
Ya s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->
mapped s ->Yo s keys ->2701132496<=w2n keys ->w2n keys<=w2n Yz ->
child_run YuR s Ybwe u ->w2n n<=4839567.
Proof.
intros Nk Small M H Bottom Fit Edge.
destruct(Yl4 _ _ _ _ _ _ _ _ s u Ybwp(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YAX _ _ _ _ V)as(p&r&Prod&Eight& ->).
cbn[eval]in Eight;injection Eight as<-.
cbn[eval extra.OPT_MMAP]in Prod;rewrite Nk in Prod;injection Prod as<-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite<-(n2w_w2n n)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdT st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yo s h)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite Bytes in Space;change(w2n Yz)with 2952790016 in Lim;lia.
Qed.
End QduQ.

Module QduR.
Import QRr QLh.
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
Import QaB QbXE QcC1 QcBo Qc2u Qdw QTM Qb5 QbWY Qb0 QT Qah QU Qcd9 Qcc Qdq Qau QIZ QIW QpN Qug Qan QIb Qaj QaM Qv9 Qev Qa9 Qca QcHC QQ QZQ QLW QpR Qab Qai Qaf QJ Qpp Qac QqU QWP Qaa QN QG Qaz Qby QcHF QcHJ QSE Qam Qlr Q9a QTl Q6O QNh Qc2t Q4B QFP QcH7 Qcf QlU Qcdr QY QiK QHa Qa7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qzk QUA Qcdv Qcdu QeW QXF Qcf QBP Q7z QcFe QcFb QcFd Qcu4 QUC Q9A.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QddI QdL6.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QaM QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg Qcf QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb QNy Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx.
Definition YlqL {F}(u:state 64 F) :=exists m,
Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\
(0<m ->exists tx,2701132496<=w2n tx/\Y9J u tx/\Yj u tx 216=panSem.Word(n2w m)).
Theorem YlqM input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
Ynm start(cut+1) ->Yf4 start(cut+1) ->Yhu start(cut+1) ->
reached QG.entry_call start Yng u ->cut+1<=clock u ->Yo u array ->YlqL u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YkOI start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjHf input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJu start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YMP start init0 M Seen)as(b3&At&ToLoop).
pose proof(YfG start b b3(proj1 M)Rb At)as<-.
pose proof(YaE _ _ _ _ ToEn).
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(YkOH input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)
as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YlRF input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor).
assert(Re:reached QG.entry_call start Yd9 e).
{ eapply Yn;[exact Ren|rewrite Yh9W;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YhoS start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;exact(conj Floor(conj(proj1 Ku)Field)).
Qed.
End QduR.

Module QduS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O.

Import Q2N QaXN.
Lemma YlqN {F}(s:state 64 F)tx hp n:
2701132496<=w2n tx ->Y9J s tx ->
Yj s tx 216=panSem.Word(n2w n) ->Yo s hp ->
w2n hp+(n+1)*8<=2952790016 ->n<=7864300.
Proof.
intros Low(p&c&ws&_&H&_&_&_& (a&f&sp& (A&_) &_&_&Top) &Bot)N Hptr Fit.
unfold Yo in Hptr;rewrite Hptr in A;injection A as<-.
rewrite N in H;injection H as<-.
destruct(N.le_gt_cases n 7864300)as[Yes|No];[exact Yes|].
assert(V:w2n(@n2w 64 n)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
rewrite V in Top,Bot.
pose proof(Top(n2w 0)ltac:(change(0<n);lia))as BaseP.
specialize(Bot(n2w 0)ltac:(change(0<n);lia)).
specialize(Top(n2w 7864300)ltac:(change(7864300<n);lia)).
unfold Yk1 in Bot,Top,BaseP.
rewrite<-(n2w_w2n p),word_mul_n2w,!word_add_n2w,w2n_n2w in Bot,Top,BaseP.
change(2701132496<=w2n tx)in Low.
change(w2n tx+400<=(w2n p+16)mod 18446744073709551616)in Bot.
pose proof(w2n_lt p)as L;change(w2n p<18446744073709551616)in L.
assert(B:w2n p+16<18446744073709551616).
{ destruct(N.lt_ge_cases(w2n p+16)18446744073709551616);[assumption|].
rewrite N.mod_eq in Bot by discriminate.
pose proof(N.div_le_lower_bound(w2n p+16)18446744073709551616 1 ltac:(discriminate)ltac:(lia));lia. }
rewrite N.mod_small in Bot by exact B.
change((w2n p+16)mod 18446744073709551616+8<=w2n hp)in BaseP;rewrite N.mod_small in BaseP by exact B.
change((w2n p+188743216)mod 18446744073709551616+8<=w2n hp)in Top.
destruct(N.lt_ge_cases(w2n p+188743216)18446744073709551616).
- rewrite N.mod_small in Top by assumption;lia.
- lia.
Qed.
End QduS.

Module QduT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qhm QcX QY QpJ QaG QaP QqZ QvE QyH Qaa QN QlR Qay QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q3o QZ QvH Qa6 QaK Qaw Qxq Q38 QaD Qa0 QbL Qe5 Qbf QaN QdY Qds Qam QcS.
Import panProps.
Import Q0F QX1 QaY QJ Qbf QYM Qb2B QmJ Q2N Q71 Qb2C QddN.

Import Q0b QaXN Qav Qae Qad.
Theorem YlqO {F}(s t:state 64 F)tx records array n be key:
code s=Yi ->Yo s array ->w2n array<=w2n Yz ->(n+1)*8<dimword 64 ->
Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
YRB s tx records array array n ->
(priced_rows s tx/\Yj s tx 0<>panSem.Word(n2w 0) /\Y9J s tx/\Yj s tx 216=panSem.Word(n2w n)) ->
follows_route(binding_tail::Ybw8)Yng s YuR t ->
exists k,Ya t(strlit "nkeys")(n2w k) /\k<=8186.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source(q&u& [= <-] &Edge&Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n/\slots ws<=8186/\stored_widths(memory s)records 0 ws/\
forall i,i<n ->w2n(Yk1 records(n2w i))+8<=w2n array).
{ destruct Source as((p&count&ws&P&Q&Len&Stored&Fund) &Tag& (p2&c2&ws2&P2&Q2&_&_&_& (h&fp&sp& (Heap&_) &_&_&Range) &_) &Slot).
rewrite P in P2;injection P2 as<-;rewrite Q in Q2;injection Q2 as<-.
specialize(Fund Tag);assert(Bound:slots ws<=8186)by lia.
unfold Yj in P;rewrite(proj1 Rows)in P;injection P as<-.
rewrite Slot in Q;injection Q as<-;unfold Yo in Hp;rewrite Hp in Heap;injection Heap as<-.
assert(Cast:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws&Len&Max&Widths&Region).
destruct(Ybwj s u array n C Hp Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
exists(slots ws);split;[|exact Max].
assert(Max0:slots ws<=92274688)by lia.
apply(YemL u t tx records array(Yab array(n2w((n+1)*8)))n be key ws);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold YRB in*;rewrite Mem;destruct Rows as(H&R&All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I)as(B&k&Cell&K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End QduT.

Module QduU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Example environment_path_slots:
first_before(Yfe "price")YeB(Yde false)=Some YfP/\
spine_slot YeB(strlit "tx")(Yde false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Import QddM QddN QcFH.
Theorem YlqP input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
Yhne e bs pl rows n bo arr/\YoV e bs bo arr/\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
YSZ e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\
Yo en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(YgQR e decoded(fun key=>w2n YG<=w2n key) /\YhnZ e decoded ts) /\2701132496<=w2n decoded/\ priced_rows en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Ywy(Yfe "price")YeB _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhoZ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YhnY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yc6 bo arr) ->
YmN(YhnX bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:YGq e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhnf e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhnS e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc6 bo arr)a(Range _ _(conj eq_refl eq_refl))
ltac:(unfold YB,Yc6;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbC _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold YB;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhnd start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)
as(next&ef&esp&Ep&Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:Ya p(strlit "tx")decoded).
{ unfold Ya in Et|-*;rewrite(Yxv _ _ _ _ _(strlit "tx")Tail eq_refl)in Et;exact Et. }
destruct(YhnM start en lower decoded M At Te Input Named)as(_&Pre&_).
refine(price_before p en decoded hp Pre(proj1 Ap)_(YlRN start m p decoded M Rm Head TpName)).
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(Yhnc en e decoded hp next ef esp _(YhnO start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End QduU.

Module QduV.
Import QRr QLh.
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
Import QaB QbXE QcC1 QcBo Qc2u Qdw QTM Qb5 QbWY Qb0 QT Qah QU Qcd9 Qcc Qdq Qau QIZ QIW QpN Qug Qan QIb Qaj QaM Qv9 Qev Qa9 Qca QcHC QQ QZQ QLW QpR Qab Qai Qaf QJ Qpp Qac QqU QWP Qaa QN QG Qaz Qby QcHF QcHJ QSE Qam Qlr Q9a QTl Q6O QNh Qc2t Q4B QFP QcH7 Qcf QlU Qcdr QY QiK QHa Qa7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qzk QUA Qcdv Qcdu QeW QXF Qcf QBP Q7z QcFe QcFb QcFd Qcu4 QUC Q9A.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QddI QdL6.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QaM QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg Qcf QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb QNy Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QddN QddO QduU QddP QbX6 QcFH.
Definition funded_count {F}(u:state 64 F) :=exists m,
Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\
(0<m ->exists tx,Ya u(strlit "tx")tx/\priced_rows u tx/\Yj u tx 0<>panSem.Word(n2w 0) /\Yj u tx 216=panSem.Word(n2w m)).
Theorem YlqQ input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
Ynm start(cut+1) ->Yf4 start(cut+1) ->Yhu start(cut+1) ->
reached QG.entry_call start Yng u ->cut+1<=clock u ->Yo u array ->funded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YkOI start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjHf input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJu start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YMP start init0 M Seen)as(b3&At&ToLoop).
pose proof(YfG start b b3(proj1 M)Rb At)as<-.
pose proof(YaE _ _ _ _ ToEn).
pose proof(YaE _ _ _ _(YdO _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(YkOH input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)
as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YlqP input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor&Price).
assert(Re:reached QG.entry_call start Yd9 e).
{ eapply Yn;[exact Ren|rewrite Yh9W;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YhoS start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;split;[exact Nu|split].
- destruct(YhnM start en(cut+1)tx M Ren ltac:(lia)Input Name)as(_&Pre&_).
pose proof(YlRO en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
exact(YlRO e u tx old(proj1 Keys)(proj1 Ptr)
(fun a _ End=>YgQa start e u a old M Re Tail(proj1 Ptr)End(proj1(proj2 OrdE)))Pe).
- split;[|exact Field].
destruct(YlRQ start u(proj1 M)Ru)as[Zero|(t&w&Tx&_&_&Tag)].
+unfold Ya in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+unfold Ya in Tx,Nu;rewrite Nu in Tx;injection Tx as<-;exact Tag.
Qed.
End QduV.

Module QduW.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
 
Import Q5E QduQ QduR QduS QduT QduV QddN.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start Yng u ->0+1+1<=clock u ->Yo u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U0&P0).
destruct(Ycu _ _ _ U0 P0)as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YzK input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlqQ input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,YkYM m goal YCZ Yng ->spine_slot m(strlit "nal")YWU=true ->
m Yng=false ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,YkYM m goal(Yfe "al_keys")YuR ->spine_slot m(strlit "nkeys")YuR=true ->goal<>YuR ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ YkOo covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yng u ->Yo u array ->YhoM u array).
{ intros u array Ru Hp;apply(YkOp 2 start u array);refine(Rows0(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkYN start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:funded_count u)by exact(Decoded(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yng in P0.
inversion P0;subst;[exfalso;unfold Yng in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YWU _|-_=>
assert(Edge:child_run Yng u YWU(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))
by(unfold Yng;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwj u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yz)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&_& (p&c&ws&_&Q&_&_&Fund) &Tag&Field).
rewrite Field in Q;injection Q as<-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(YkYN start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeF _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YemI u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
assert(Ct:funded_count u)by exact(Decoded(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n' &Nal' &Fit' &Rows').
unfold Ya in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0&Tx' &Price&Tag&_).
unfold Ya in Tx';rewrite Tx in Tx';injection Tx' as<-.
exact(YlqO u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(conj Price(conj Tag(conj Wide Slot216)))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path Slot);exact Kc.
+exact Lc.
Qed.
 
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYb(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYd(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkYa s ->q<>YkYa ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 YkYU YkYa)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYc(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y63 warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYe as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y63 copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYf as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y63 YkYU YkYa)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct YkYg as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Yb2 QG.entry_call start warm_body row ->
Yb2 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkYW)warm_body row(address_limit+1)).
Proof.
apply YkOt;[discriminate|exact(YkYi)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkYW in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdm(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkYW;cbn[eval OPT_MMAP];pose proof(YkYh x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:Yb2 QG.entry_call start YXu row ->
Yb2 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkYX)YXu row address_limit).
Proof.
apply YkOt;[discriminate|exact(YkYj)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nal")YXu st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYh x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:Yb2 QG.entry_call start YkYZ row ->
Yb2 QG.entry_call start YkYa(scan_cost(below(strlit "i")YkYY)YkYZ row slot_room).
Proof.
apply YkOt;[discriminate|exact(YkYk)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nkeys")YkYZ st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYh x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq,slot_room in*;lia].
Qed.
End Loops.
End QduW.

Module QduX.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAp QdLJ Qzh QdLK QdLk Q9t Q4v QYM.

Import QdLl QsD QdLm.
 
Definition YlqR:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nal")))
(Dec(strlit "acc2")One(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 208)]);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 24)]])
(Dec(strlit "ns")One(panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 16)]))
(Dec(strlit "j")One(panLang.Const(n2w 0))
(Seq YkYF(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))))).
Lemma YlqS:copy_loop=YlqR.
Proof. vm_compute;reflexivity. Qed.
Definition YlqT:N:=2*10^12.
Definition YlqU(ak k:word 64)m t a:=chain(ak+k*n2w 52)%w 52 m/\a<=1000+3000*m+9000*t.
Lemma YlqV t n:t<2^63 ->n<2^63 ->(if word_cmp asm.Less(n2w t:word 64)(n2w n)then n2w 1 else n2w 0:word 64)<>n2w 0 ->t<n.
Proof.
intros T N0 H;rewrite(QdNk.small_less t n T N0)in H;destruct(N.ltb_spec t n);[assumption|contradiction H;reflexivity].
Qed.
Theorem YlqW F(s:state 64 F)r n:mapped s ->Ya s(strlit "i")(n2w r) ->Ya s(strlit "nal")(n2w n) ->r<=n ->n<=20000 ->
Qc9.YbL s copy_loop YlqT.
Proof.
intros M Hi Hn Le Small;rewrite YlqS.
destruct(YkPH F s[strlit "tx";strlit "al_keys";strlit "k"])as(vs&L&En).
destruct vs as[|tx[|ak[|k[|? ?]]]];try discriminate L;clear L.
refine(goes_work F YkYI 40 YlqR s((strlit "i",ValWord(n2w r))::(strlit "nal",ValWord(n2w n))::ZIP([strlit "tx";strlit "al_keys";strlit "k"],[tx;ak;k]))YlqT(YkYJ F)M _ _).
{ intros x v u A B;cbn[assoc]in A.
destruct(YeO x(strlit "i"))as[->|_];[injection A as<-;unfold Ya in Hi;rewrite Hi in B;injection B as<-;reflexivity|].
destruct(YeO x(strlit "nal"))as[->|_];[injection A as<-;unfold Ya in Hn;rewrite Hn in B;injection B as<-;reflexivity|].
exact(En x v u A B). }
intros w Ws;clear M Hi Hn En Ws s;unfold YlqT;change(2*10^12)with 2000000000000.
cbn[ZIP];unfold YlqR,YkYF,YkYI.
destruct tx as[[tx]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(Yfk(fun l _ a=>exists m t,l=[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\t<=n/\YlqU ak k m t a)).
1:{ exists 0,r;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[exact Le|split;[left;reflexivity|unfold after;lia]]]. }
intros l u a(m&t& -> &Lt&Ch&Co);pose proof(YkXw _ 52 m eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[cbv beta;unfold YlqU,after in*;lia|split;intro G;walk].
all:cbv beta;unfold YlqU in*.
all:try(apply YlqV in G;[|lia|lia]).
all:try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
match E with(strlit "j",_)::(strlit "ns",?ns)::(strlit "acc2",?acc)::_=>
apply(Yfk(fun l _ b=>exists m1 jj,l=(strlit "j",ValWord jj)::(strlit "ns",ns)::(strlit "acc2",acc)::[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m1)%w)] /\chain(ak+k*n2w 52)%w 52 m1/\b<=2000+3000*m1+9000*t));
[eexists m,_;split;[reflexivity|split;[exact Ch|unfold after in*;lia]]|]end end).
clear dependent a. intros l1 u1 b1(m1&jj& -> &Ch1&Co1);pose proof(YkXw _ 52 m1 eq_refl Ch1)as Top1;unfold Yi7 in Top1.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G1;walk].
all:cbv beta;try solve[nums].
all:try(lazymatch goal with S:copied[Val(Word(?x+(?y+n2w ?mm)*n2w 52)%w);_;_]_,C:chain _ 52 ?mm|- exists _ _,_=>
exists(mm+1);eexists;split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]];
cbn[copied]in S;let P:=fresh "P" in pose proof(YkY6 _ _ S ltac:(vm_compute;discriminate))as P;
replace(x+(y+n2w mm)*n2w 52)%w with(x+y*n2w 52+n2w(52*mm))%w in P by
(rewrite<-(n2w_w2n x),<-(n2w_w2n y),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia);
apply(YkXv _ 52 mm eq_refl C P);change(2^63)with 9223372036854775808;lia end).
exists m1,(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|split;[exact Ch1|nums]]].
}
all:match goal with|- goes _ _(While _ _) (_::_::?R)_ _ _ _ _ _=>
apply(Yfk(fun l _ a=>exists t,l=(strlit "i",ValWord(n2w t))::(strlit "nal",ValWord(n2w n))::R/\t<=n/\a<=1000+9000*t));
[exists r;split;[reflexivity|split;[exact Le|unfold after;lia]]|]end.
all:intros ? ? ? (t& -> &Lt&Co);reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try(apply YlqV in G;[|lia|lia]);try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E _ ?a0 _ _ _ _=>
apply(Yfk(fun l _ b=>l=E/\b=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;try solve[nums]]]end).
all:try(exists(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|nums]]).
Qed.
End QduX.

Module QduY.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
Import Q5E QduQ QduR QduS QduT QduV QddN QdL8 QdLm QduW.

 
Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Local Definition cursor_at(st:state 64 HostMemory.HostMemory):=exists j n,Ya st(strlit "i") (n2w j) /\Ya st(strlit "nal") (n2w n) /\j<=n/\n<=address_limit.
Lemma YlqX s:reached QG.entry_call start copy_loop s ->cursor_at s.
Proof.
refine(YkOs QG.entry_call start(below(strlit "i")YkYX)YXu cursor_at _ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(copy_entry start M q u x R E No)as(Z&y&Ry& ->);destruct(copy_count start Counts _ Ry)as(n&H&Le).
exists 0,n;split;[exact Z|split;[|split;[lia|exact Le]]].
exact(YkYh y(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H).
- intros x v t r _(j&n&Hj&Hn&Le&Fit)G Nz _ Run Way.
assert(Small:n<2^63)by(unfold address_limit in Fit;change(2^63)with 9223372036854775808;lia).
assert(En:eval x YkYX=Some(ValWord(n2w n)))by exact Hn.
assert(Wn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkOM x(strlit "i")YkYX j(n2w n)v Hj En ltac:(lia)ltac:(rewrite Wn;exact Small)G Nz)as Lt;rewrite Wn in Lt.
pose proof(Yary _ _ _ YkYj(dec_clock x)(n2w j)Hj)as X;rewrite Run in X.
exists(j+1),n;split;[|split;[exact(Ycdm(strlit "nal")YXu x t r _(proj1(proj2 loop_shapes))Way En Run)|split;[lia|exact Fit]]].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X].
Qed.
Theorem YlqY:Yb2 QG.entry_call start copy_loop QduX.YlqT.
Proof.
intros s r t k R Ms;destruct(YlqX s R)as(j&n&Hj&Hn&Le&Fit).
exact(QduX.YlqW _ s j n Ms Hj Hn Le ltac:(unfold address_limit in Fit;lia)r t k).
Qed.
End Loop.
End QduY.

Module QduZ.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAp QdLJ Qzh QdLK QdLk Qam QEA QdMh Qld.
 
Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl")))
(DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)]
(Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]])))
(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",Ygo push_price)].
Lemma YlqZ:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylqa F:@spec_ok F(strlit "memcpy") (Ygo 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S[Hx Hr].
refine(QAp.Y9Q F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with[_;_;panSem.Val(Word n)]=>YiE(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold YiE,Yi7;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_lst_push));[tables;[exact(Y0w F)|exact(Ylqa F)]|exact YlqZ|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in*;lia|apply Hr;[unfold push_price,after in*;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;
unfold after,YiE,Yi7 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Ycm F YI log_loop log_loop_price.
Proof.
refine(Ytw F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(2421*10^18)with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(Yfk(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkXw _ 8 m eq_refl Ch)as Top;unfold Yi7 in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkXv _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
apply(Yfk(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End QduZ.

Module Qdua.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaaT.
Definition Ylqb(p:prog 64):=match p with
|Seq panLang.Skip(DecCall nm _ _ _ _)=>bool_decide(nm=strlit "ak")|_=>false end.
Definition Ylqc:=spine_route Ylqb YOj.
Definition Ylqd:=fold_left Yqa(map strlit
["tx_is_blob";"tx_is_setcode";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"msg_new"])Ybca.
Lemma Ylqe {F} low:@Yso(YaJ low)F Ylqd.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)_ _(Ybcb low)). Qed.
Lemma Ylqf:unique_route Ylqc Ylqb YOj Ybdx.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylqg:arena_check Ylqd(before_mark Ylqb YOj)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylqh {F}(s t:state 64 F)keys n stop:
mapped s ->Yo s stop ->w2n keys+52*w2n n+8<=w2n stop<=w2n Yz ->
Ya s(strlit "al_keys")keys ->Ya s(strlit "nkeys")n ->
follows_route Ylqc YOj s Ybdx t ->
Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n/\
exists h,Yo t h/\w2n keys+52*w2n n+8<=w2n h<=w2n Yz.
Proof.
intros M Hp Bound Keys Nkeys Path;pose proof(proj1 M)as C.
split;[unfold Ya;rewrite(Yl6 _ _ _ _(strlit "al_keys")s t Ylqf eq_refl C Path);exact Keys|].
split;[unfold Ya;rewrite(Yl6 _ _ _ _(strlit "nkeys")s t Ylqf eq_refl C Path);exact Nkeys|].
pose proof(Ytx _ _ Ylqb _ _ s t Ylqf eq_refl C Path)as P.
destruct(YfH _ _ _ _ _ P)as(z&Run&Eq).
set(low:=w2n keys+52*w2n n+8).
assert(At:YaJ low(globals s))by(exists stop;auto).
pose proof(YpB _(YsE low)_(Ylqe low)_ Ylqg s z None M At Run Logic.I)as H.
pose proof(f_equal snd Eq)as G;change(globals z=globals t)in G;unfold YaJ in H;rewrite G in H;exact H.
Qed.
End Qdua.

Module Qdub.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QlA QlV QsS QWa Qaa4 Qab Q5D QaRb Q6h.
Lemma Ylqi {F}(s last:state 64 F)tab m:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->
w2n m+176<=w2n tab ->
follows_route[binding_tail;seq_second;seq_second]Ybcf s Y37 last ->
Ybcj last m.
Proof.
intros M Hp Base Lim Al Room Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Yl4 _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbWV entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
pose proof(YbcZ entry z tab(n2w 20)(n2w 64)_(proj1 M)Hp Lim eq_refl eq_refl ltac:(reflexivity)Body)as Storage.
assert(Init:YaJ 0(globals entry))by(exists tab;split;[exact Hp|lia]).
pose proof(Y14 entry z _ _ 0 Ybch M Init Body(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(Ybcd z tab keys nodes order(n2w 0)20 24 64 Lay Storage Top)as Back.
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>
exact(proj1(Ybck st t tab keys nodes order m(YQ _ _ _ _ Body M) (YaS _ _ _)Room(conj Lay H)Empty Back E))end.
Qed.


Theorem Ylqj {F}(start last:state 64 F)m:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y37 last ->
Ya last(strlit "m")m ->Ybcj last m.
Proof.
intros M Base At Msg.
destruct(YeF _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MuMsg:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(Yl6 _ _ _ _(strlit "m")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof Site as Su;rewrite(proj1 address_constructor_syntax)in Su.
pose proof(reached_child _ _ _ _ _ _ Su Edge)as Bind.
destruct(YbvW start v Ybcf M Base eq_refl Bind)as(tab&Hp&Lo&Hi&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(Ybcg,u)=(None,v) |- _=>
destruct(Ybj _ _ _ _ E)as(_&G);
assert(Hu:Yo u tab)by(unfold Yo in*;rewrite<-G;exact Hp);
exact(Ylqi v last tab m(YQ _ _ _ _ E Mu)Hp Lo Hi Al(Ycbk start u m tab M Base Site MuMsg Hu)Tail)end.
Qed.
End Qdub.

Module Qduc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h.
Theorem Ylqk {F}(start s t:state 64 F)tab m:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YPY s ->
Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd2d s tab ->YbvU s tab ->
follows_route[seq_second;seq_second]YPY s Ybdx t ->
Ya t(strlit "aa")tab/\Yd2d t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Base At Aa Low Table(array&n&A&Nl&Bound)Prefix.
pose proof(path_mapped _ _ _ _ M At)as Map.
assert(Heap:YbvT YPY s tab).
{ intros v Site;destruct(Ybe5 start s tab M Base At Aa v Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(YbvX start s v hp M Base At Site Hp)))). }
rewrite(proj1 access_commands)in Prefix;destruct Prefix as(r&v& [= <-] &Reset&b&z& [= <-] &Loop&_& <-).
inversion Reset;subst;match goal with E:evaluate(Assign _ _ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
lazymatch type of Loop with child_run _ ?st _ _=>set(en:=st)in*end.
inversion Loop;subst.
assert(Reach:reached YPY s access_loop en).
{ rewrite(proj1 access_commands);eapply reached_child;[eapply reached_child;[apply reached_root|exact Reset]|apply seq_left_run]. }
lazymatch goal with E:evaluate(access_loop,en)=(None,?u) |- _=>
apply(Yd2r _ _ tab m array n Heap(YbvY start s tab M Base At Aa)0 en u Reach Map ltac:(apply Yat;[discriminate|exact Aa])Low Table);
[apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact Nl]|apply YaS|apply N.le_0_l|exact Bound|exact E]end.
Qed.

Theorem Ylql {F}(start s u t:state 64 F)m tab:
mapped start ->base_addr start=n2w sourceBase ->Ybvl start ->
reached QG.entry_call start Y37 s ->Ybcj s m ->Ya s(strlit "m")m ->
Ya s(strlit "aa")tab ->follows_route Ybdr Y37 s YPY u ->
follows_route[seq_second;seq_second]YPY u Ybdx t ->
Ya t(strlit "aa")tab/\Yd2d t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Base Inputs Site Init Msg Aa Warm Rows.
pose proof(path_mapped _ _ _ _ M Site)as Map.
destruct(Ybdu start M Base s tab Site Aa)as(base&Ptr&Space).
destruct(Yd2v start s u m base tab M Base Site Map Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&Gas).
pose proof(Ybvi s u tab m base Map Init Aa Ptr Space Warm(Ybvm start s m tab M Base Inputs Site Init Msg Aa))as Array.
destruct Init as(a&ks&ns&ord&A&Low&Rest);unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(Ylqk start u t tab m M Base(Yn _ _ _ _ _ _ Site(YdO _ _ _ _ _ Warm))Au Low(Yd2f u tab keys nodes order L)Array Rows)as(Af&End&G).
exact(conj Af(conj End(eq_trans G Gas))).
Qed.
End Qduc.

Module Qdud.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao QbN Qaj Qau Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qad ProtectedGlobal.
Import QEj Qby QcB QdI Qah Qbk Q5L Qam Qgx Ql3 QcG QcY Qdx Qeq Qbr Qdi Q0b Q5E Q9O QYM QZ Qb1p QaD Qb2i Qka QuJ QbJ Qbf Qch QaGC Qcb QFN Q7l Q8q Q8G Qa0 Qb2g QsS Q5D Q8c QvE QqZ Q1V Q18 QiO QbC Qw5 Qb2j Q6g Q6h Qdub Q5U.
Definition Ylqm:=spine_route Ybcl Yeni.
Example message_to_sender_route:
unique_route(binding_tail::Ylqm)Ybcl YYs Y37/\slot_route(strlit "m")Ylqm Yeni=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylqn {F}(start s:state 64 F):
mapped start ->reached QG.entry_call start Y37 s ->exists m,Ya s(strlit "m")m.
Proof.
intros M Site;destruct message_to_sender_route as(U&Frame).
destruct(YeF _ _ _ _ _ _ U(proj1 M)Site)as(en&Origin&q&u& [= <-] &Edge&Tail).
pose proof(YP _ _(proj1 M)_ _ Origin)as C.
destruct(Yl4 _ _ _ _ _ _ _ _ en u U C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yai en _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(Ybvn(set_locals ls(dec_clock en))z val C Call)as(m&P& -> &_).
exists m;unfold Ya;lazymatch type of Tail with follows_route _ _ ?st _ _=>rewrite(Yl6 Ylqm Ybcl Yeni Y37(strlit "m")st s(proj2 U)Frame(Yfb _ _ _ _ C Edge)Tail);apply YaS end.
Qed.
End Qdud.

Module Qdue.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaZ QaaT QaaY QaaU QaEo QQb Qaaa Qdua Qb2E.
Definition Ylqo(p:prog 64):=match p with
|Seq(Assign Local _ _) (Seq(While(Cmp Less _(Var Local k))_)_)=>bool_decide(k=strlit "nkeys")|_=>false end.
Lemma Ylqp:unique_route[seq_second;binding_tail]Ylqo Ybdx Yd3D.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdue.

Module Qduf.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao QbN Qaj Qau Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qad ProtectedGlobal.
Import QEj Qby QcB QdI Qah Qbk Q5L Qam Qgx Ql3 QcG QcY Qdx Qeq Qbr Qdi Q0b Q5E Q9O QYM QZ Qb1p QaD Qb2i Qka QuJ QbJ Qbf Qch QaGC Qcb QFN Q7l Q8q Q8G Qa0 Qb2g QsS Q5D Q8c QvE QqZ Q1V Q18 QiO QbC Qw5 Qb2j Q6g Q6h Qdub Q5U Qduc QaaE QyH Qdua Qdud.
Example reached_address_rows_route:unique_route[seq_second;seq_second]Ylqb YPY Ybdx.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylqq {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Ybvl start ->
reached QG.entry_call start Ybdx s ->exists aa,Ya s(strlit "aa")aa/\Yd2d s aa.
Proof.
intros M B Arrays Site.
destruct(YeF _ _ _ _ _ _ reached_address_rows_route(proj1 M)Site)as(v&V&Rows).
destruct(YeF _ _ _ _ _ _ Ybvh(proj1 M)V)as(w&W&Warm).
destruct(Ylqn start w M W)as(m&Msg).
pose proof(Ylqj start w m M B W Msg)as Init.
destruct Init as(aa&k&n&o&Aa&Room&Data).
assert(Init:Ybcj w m)by(exists aa,k,n,o;auto).
destruct(Ylql start w v s m aa M B Arrays W Init Msg Aa Warm Rows)as(As&Layout&_).
exists aa;auto.
Qed.
End Qduf.

Module Qdug.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaT QaaU QaaV QaaW QaaX Qhm QaaY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG QkL QvA QaU Qmy QdUi QdUh QdUj Qve Qdz QaI Qas Qtl Qxn.

Import Qdl QbW Qfi Qa5 Qas QaI Qmy QdUi Qtl Qgk Qfp QdcV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
 
Lemma Ylqr {F}(s:state 64 F)tab cap keys nodes order pos next size lanes half:
Y28 s tab keys nodes order size(8*lanes)cap pos next ->Ybcc s keys nodes order cap ->2<=cap ->0<w2n next<=cap+1 ->w2n next=2*w2n pos ->cap=2*half ->
sourceBase<=w2n tab ->Yky size ->1<=lanes ->
exists hp r,Yx r=tab/\Yo s hp/\w2n hp<=w2n Yz/\w2n tab<=w2n hp/\Ybe s hp r.
Proof.
intros(Fresh&root&live&tag& [Route Link] &Before)(Ak&An&Ao&hp&Hp&Grow&Lim)Min Nx Two ->Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yx:=tab;Yau:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YJg;unfold YYq,table_stride,YcZ;cbn[Yx Yau table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
right;exists pos,next;split;[split;[exact Fresh|exists root,live,tag;auto]|split;[lia|exact Two]].
Qed.
Lemma Ylqs {F}(s:state 64 F)tab keys nodes order size lanes half:
fresh_layout s tab keys nodes order(n2w 0)size(8*lanes) (2*half) (n2w 1) ->Yd6 s tab ->Ybcc s keys nodes order(2*half) ->1<=half ->
sourceBase<=w2n tab ->Yky size ->1<=lanes ->
exists hp r,Yx r=tab/\Yo s hp/\w2n hp<=w2n Yz/\w2n tab<=w2n hp/\Ybe s hp r.
Proof.
intros Fresh Empty(Ak&An&Ao&hp&Hp&Grow&Lim)Min Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yx:=tab;Yau:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YJg;unfold YYq,table_stride,YcZ;cbn[Yx Yau table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
left;split;[exact(proj1 Fresh)|split;[exact(proj2 Fresh)|exact Empty]].
Qed.
Definition ready_table {F}(s:state 64 F)tab:=exists hp r,Yx r=tab/\Yo s hp/\w2n hp<=w2n Yz/\w2n tab<=w2n hp/\Ybe s hp r.
Lemma Ylqt {F}(s:state 64 F)tab:sourceBase<=w2n tab ->Yd2d s tab ->ready_table s tab.
Proof.
intros Base(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even).
exact(Ylqr s tab cap keys nodes order pos next 20 3 half Link Back Min Nx Two Even Base ltac:(unfold Yky;auto)ltac:(lia)).
Qed.
Lemma Ylqu {F}(s:state 64 F)tab:sourceBase<=w2n tab ->storage_table_state s tab ->ready_table s tab.
Proof.
intros Base[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even)].
- exact(Ylqs s tab keys nodes order 52 7 8 Fresh Empty Back ltac:(lia)Base ltac:(unfold Yky;auto)ltac:(lia)).
- exact(Ylqr s tab cap keys nodes order pos next 52 7 half Link Back Min Nx Two Even Base ltac:(unfold Yky;auto)ltac:(lia)).
Qed.
Lemma ready_heap {F}(s:state 64 F)tab:ready_table s tab ->has_heap s.
Proof. intros(hp&r&_&Hp&Lim&_);exists 0,hp;split;[exact Hp|lia]. Qed.
Lemma Ylqv {F}(s:state 64 F)tab:sourceBase<=w2n tab ->ready_table s tab ->room s<=251658241.
Proof.
intros Base(hp&r&_&Hp&Lim&Le&_);rewrite(YDg s hp Hp Lim);unfold sourceBase in Base;change(w2n Yz)with 2952790016 in*;lia.
Qed.
 
Definition insertion(name:varname)(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;e;Const(n2w 1)].
Lemma Ylqw {F}(s:state 64 F)name e tab:mapped s ->Ya s name tab ->ready_table s tab ->
YfJ 12 s(insertion name e) (YI(insertion name e)+(Yya+0)).
Proof.
intros M Aa(hp&r&Addr&Hp&Lim&_&Ready).
apply alive_call;[exact M| |reflexivity|intros;discriminate|intros;discriminate].
intros body ls rt(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Local name;e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Aa;rewrite Aa in Args.
destruct(eval s e)as[v|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch goal with|- YfJ _ ?x _ _=>set(en:=x)end.
refine(YlOj 12 en hp r(panSem.Word(n2w 1))ltac:(lia)_(ex_intro _ 0(ex_intro _ hp(conj Hp(conj(N.le_0_l _)Lim))))eq_refl).
split;[exact M|split;[unfold Ya;rewrite Addr;reflexivity|split;[exact Hp|split;[exact Lim|exact(QYQ.YCO s en hp r eq_refl Ready)]]]].
Qed.
 
Theorem Ylqx {F} C g b(I:state 64 F ->N ->Prop)row fail:
(forall s n v r u k,I s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,u) ->r<>Some TimeOut ->
source_work YI b(dec_clock s)=Some k ->
match r with None|Some panSem.Continue=>k+C*room u<=row+C*room s/\exists m,m<n/\I u m|_=>k<=fail end) ->
forall n s r t,I s n ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YI(While g b)s=Some k ->
k<=YI(While g b)+(YI(While g b)+row)*n+fail+C*room s.
Proof.
intro Step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t J E Good k W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:Ck;[injection W as<-;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(Nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI b(dec_clock s))as[j Jw].
pose proof(Step _ _ _ _ _ _ J G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)Ck B Nt Jw)as Next.
rewrite<-Ybb,Jw in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;nia].
all:destruct Next as(Paid&m&Less&Inv);
destruct(YaN YI(While g b)u)as[h H];
pose proof(IH _ Less u _ _ Inv E Good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdug.

Module Qduh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaT QaaU QaaV QaaW QaaX Qhm QaaY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaZ QaaT QaaY QaaU QaEo QQb Qaaa Qdua Qb2E.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae Qay Qab Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao QbN Qaj Qau Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qad ProtectedGlobal.
Import QEj Qby QcB QdI Qah Qbk Q5L Qam Qgx Ql3 QcG QcY Qdx Qeq Qbr Qdi Q0b Q5E Q9O QYM QZ Qb1p QaD Qb2i Qka QuJ QbJ Qbf Qch QaGC Qcb QFN Q7l Q8q Q8G Qa0 Qb2g QsS Q5D Q8c QvE QqZ Q1V Q18 QiO QbC Qw5 Qb2j Q6g Q6h Qdub Q5U Qduc QaaE QyH Qdua Qdud.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q4v Q5E Qe5 QaGD QaGE Q9O Q0F Q0b QaGF QbWr QaGG QbWs QaGC QbWt QbWw QbWp Qb2E QaXN.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm Q5E QduQ QduR QduS QduT QduV QddN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h Qej QCq QaaP QaO Q5c QkV Qbz Qfl QaaC Qaa2 QaaS QaaT QaaU QaaV QaaW QaaX Qhm QaaY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Qab QaaJ QaaE QaaL Q6g Q6h.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG QkL QvA QaU Qmy QdUi QdUh QdUj Qve Qdz QaI Qas Qtl Qxn.

Import Qdl QbW Qfi Qa5 Qas QaI Qmy QdUi Qtl Qgk Qfp QdcV Qdue Qduf Qduc QaaJ QaaY QaaZ QaaU QyH QbS Qat QdL8 QdL6 QbWx QcFZ QduW Qdug.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
 
Example loops_same:QdLm.warm_loop=access_loop/\QdLm.YkYa=storage_loop/\QdLm.Y63 QdLm.warm_mark QdLm.warm_loop=YPY/\QdLm.Y63 QdLm.YkYU QdLm.YkYa=Yd3D.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example bodies_same:Ybdw=Seq(insertion(strlit "aa")access_key)Ybcp/\Yd3G=Seq(insertion(strlit "ak")Yuk)Ybcp.
Proof. vm_compute;split;reflexivity. Qed.
Definition round_fee:N:=60800.
Example keys_small:YI(insertion(strlit "aa")access_key)<=60/\YI(insertion(strlit "ak")Yuk)<=60.
Proof. vm_compute;split;discriminate. Qed.
Lemma Ylqy {F}:@Ycm F YI Ybcp 20.
Proof.
assert(Q:exists n,YdJ(fun _=>None)Ybcp=Some n/\n<=20)by(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]).
destruct Q as(n&Q&Le);intros z r t k Mz E Nt W.
pose proof(Ye6(fun _=>None)ltac:(intros f ps p sh m _ X;discriminate X)Ybcp n Q z r t k Mz E Nt W);lia.
Qed.
Lemma Ylqz {F}(s:state 64 F)name e tab:YI(insertion name e)<=60 ->mapped s ->Ya s name tab ->ready_table s tab ->
YfJ 12 s(Seq(insertion name e)Ybcp)round_fee.
Proof.
intros Small M Aa Ready.
refine(YuC 12 s _ _ _(Yub 12 s _ _ _ 20(Ylqw s name e tab M Aa Ready)_)_).
- intros u E Hu;pose proof(YQ _ _ _ _ E M)as Mu;exact(YHw 12 u Ybcp 20 eq_refl Mu Hu(fun r t k=>Ylqy u r t k Mu)).
- unfold round_fee,Yya;lia.
Qed.
Lemma Ylr0 {F}(s:state 64 F)e j(n w:word 64):Ya s YuQ(n2w j) ->eval s e=Some(ValWord n) ->j<=w2n n ->
eval s(Cmp Less(Var Local YuQ)e)=Some(ValWord w) ->w<>n2w 0 ->j<w2n n.
Proof.
intros I N0 J G Nz;destruct(N.eq_dec j(w2n n))as[->|Ne];[|lia];exfalso.
rewrite n2w_w2n in I;cbn[eval]in G;unfold Ya in I;rewrite I,N0 in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;contradiction.
Qed.
 
Theorem Ylr1 {F} m i g b rest(start u s:state 64 F)q:YkYR m i(While g b)rest ->panSem.code start=Yi ->
reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->
exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x/\
evaluate(Assign Local i(panLang.Const(n2w 0)),x)=(None,s).
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(YkYS m u s q _ D(YP _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc5 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(Yki _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst;pose proof Run as Keep.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists x;split;[exact Rx|split;[reflexivity|exact Keep]].
Qed.
Lemma Ylr2 {F}(s:state 64 F)k(a b:word 64):Ya s k a ->Ya s k b ->a=b.
Proof. unfold Ya;intros A B;rewrite A in B;exact(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>a end)B). Qed.
Section Warm.
Context(start:state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Definition Ylr3(s:St)(n:N):=exists(v:St)tab array c j,reached QG.entry_call start YPY v/\Ya v(strlit "aa")tab/\
reached YPY v access_loop s/\mapped s/\Ya s(strlit "aa")tab/\Yd2d s tab/\Ya s(strlit "al_addrs")array/\
Ya s(strlit "nal")c/\Ya s YuQ(n2w j) /\j<=w2n(c+n2w 1)%w/\YM7 s tab array(w2n(c+n2w 1)%w) /\n=w2n(c+n2w 1)%w-j.
Lemma Ylr4(v:St)tab:reached QG.entry_call start YPY v ->Ya v(strlit "aa")tab ->YbvT YPY v tab.
Proof.
intros At Aa t Site;destruct(Ybe5 start v tab M Base At Aa t Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(YbvX start v t hp M Base At Site Hp)))).
Qed.
Lemma Ylr5(s u:St)n w:Ylr3 s n ->eval s Ybdv=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Ybdw,dec_clock s)=(None,u) ->
exists m,m<n/\Ylr3 u m.
Proof.
intros(v&tab&array&c&j&At&Av&Path&Ms&Aa&Layout&A&Nl&I&J&Bound& ->)G Nz Tick Iter.
assert(Lt:j<w2n(c+n2w 1)%w)by exact(Ylr0 s _ j _ w I(Ybd s _ _ _ Nl)J G Nz).
pose proof(YbvY start v tab M Base At Av)as Low.
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Body.
assert(Room:w2n(n2w 0:word 64)+176<=w2n tab)by(unfold sourceBase in Low;change(w2n(n2w 0:word 64))with 0;lia).
destruct(Yd2q YPY v(dec_clock s)u tab(n2w 0)array _ j(Ylr4 v tab At Av)Low Body Ms Aa Room Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&_).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
exists(w2n(c+n2w 1)%w-(j+1));split;[lia|].
exists v,tab,array,c,(j+1);split;[exact At|split;[exact Av|split;[exact Next|split;[exact(YQ _ _ _ _ Iter Ms)|split;[exact Au|split;[exact Lu|]]]]]].
split;[unfold Ya;rewrite(QaP.Ybk(strlit "al_addrs")Ybdw eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaP.Ybk(strlit "nal")Ybdw eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact Iu|split;[lia|split;[exact Bu|reflexivity]]].
Qed.
Hypothesis Arrays:Ybvl start.
Hypothesis Counts:QduW.row_counts start.
Lemma Ylr6(x:St):reached QG.entry_call start YPY x ->evaluate(Assign Local(strlit "i")(panLang.Const(n2w 0)),x)=(None,set_var(strlit "i")(ValWord(n2w 0))x) ->exists n,n<=QduW.address_limit+1/\Ylr3(set_var(strlit "i")(ValWord(n2w 0))x)n.
Proof.
intros V Reset.
destruct(QduW.warm_count start Counts x ltac:(rewrite(proj1(proj2(proj2 loops_same)));exact V))as(c&Nl&Le).
destruct(YeF _ _ _ _ _ _ Ybvh(proj1 M)V)as(w&W&Warm).
pose proof(path_mapped _ _ _ _ M W)as Mw;pose proof(path_mapped _ _ _ _ M V)as Mx.
destruct(Ylqn start w M W)as(m&Msg).
pose proof(Ylqj start w m M Base W Msg)as Init.
pose proof Init as(tab&k0&n0&o0&Aa&Low&_).
destruct(Ybdu start M Base w tab W Aa)as(base&Ptr&Space).
destruct(Yd2v start w x m base tab M Base W Mw Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&_).
pose proof(Ybvi w x tab m base Mw Init Aa Ptr Space Warm(Ybvm start w m tab M Base Arrays W Init Msg Aa))as(array&c' &A&Nl' &Bound).
assert(c'=n2w c)by(unfold Ya in Nl,Nl';rewrite Nl in Nl';injection Nl' as<-;reflexivity);subst c'.
set(s:=set_var(strlit "i")(ValWord(n2w 0))x).
assert(Cnt:w2n(n2w c+n2w 1:word 64)%w<=QduW.address_limit+1).
{ rewrite word_add_n2w,w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|lia]. }
exists(w2n(n2w c+n2w 1:word 64)%w-0);split;[lia|].
exists x,tab,array,(n2w c),0;split;[exact V|split;[exact Au|split]].
- pose proof(proj1 access_commands)as Shape;rewrite Shape.
eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run _ _ x s)]|apply seq_left_run].
exact Reset.
- split;[exact Mx|split;[unfold s;apply Yat;[discriminate|exact Au]|split;[exact(Yd2f x tab keys nodes order L)|]]].
split;[unfold s;apply Yat;[discriminate|exact A]|split;[unfold s;apply Yat;[discriminate|exact Nl]|split;[apply YaS|split;[lia|split;[exact Bound|reflexivity]]]]].
Qed.
Lemma Ylr7(s:St):reached QG.entry_call start access_loop s ->exists n,n<=QduW.address_limit+1/\Ylr3 s n.
Proof.
refine(YkOs QG.entry_call start Ybdv Ybdw(fun s=>exists n,n<=QduW.address_limit+1/\Ylr3 s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Ylr1 _ _ _ _ _ start u x q YkYb(proj1 M)R E No ltac:(vm_compute;discriminate))as(y&Ry& -> &Reset).
change(reached QG.entry_call start(QdLm.Y63 QdLm.warm_mark QdLm.warm_loop)y)in Ry.
rewrite(proj1(proj2(proj2 loops_same)))in Ry;exact(Ylr6 y Ry Reset).
- intros x w t r _(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfQ _(proj2(proj2 access_commands))_ _ _ Run)]);subst r.
destruct(Ylr5 x t n w I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
 
Definition Ylr8:=YI access_loop+(YI access_loop+round_fee)*(QduW.address_limit+1)+12*251658241.
Theorem Ylr9 fail:Yb2 QG.entry_call start Ybdw fail ->Yb2 QG.entry_call start access_loop(Ylr8+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(Ylr7 s R)as(n&Le&I).
set(inv:=fun x m=>Ylr3 x m/\reached QG.entry_call start access_loop x).
assert(Bound:k<=YI access_loop+(YI access_loop+round_fee)*n+fail+12*room s).
{ refine(Ylqx 12 Ybdv Ybdw inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(v&tab&array&c&j&At&Av&Path&Mx&Aa&Layout&_).
pose proof(YbvY start v tab M Base At Av)as Low.
pose proof(YfQ _(proj2(proj2 access_commands))_ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YfJ 12(dec_clock x)Ybdw round_fee).
{ rewrite(proj1 bodies_same);exact(Ylqz(dec_clock x) (strlit "aa")access_key tab(proj1 keys_small)Mx Aa(Ylqt(dec_clock x)tab Low Layout)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(Ylr5 x u m w Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(v&tab&array&c&j&At&Av&_&_&_&Layout&_).
pose proof(YbvY start v tab M Base At Av)as Low.
pose proof(Ylqv s tab Low(Ylqt s tab Low Layout))as Rs.
unfold Ylr8;nia.
Qed.
 
Hypothesis Keys:YemO start.
Definition slot_state(s:St)(n:N):=exists tab array c j,sourceBase<=w2n tab/\(0<w2n c ->w2n array+52*w2n c+7<=w2n tab) /\mapped s/\Ya s(strlit "ak")tab/\storage_table_state s tab/\
Ya s(strlit "al_keys")array/\Ya s(strlit "nkeys")c/\Ya s YuQ(n2w j) /\j<=w2n c/\n=w2n c-j.
Lemma YlrA:ordinary_with_bytes Yd3G=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_next(s u:St)n w:reached QG.entry_call start storage_loop s ->slot_state s n ->eval s storage_guard=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->
evaluate(Yd3G,dec_clock s)=(None,u) ->exists m,m<n/\slot_state u m.
Proof.
intros Site(tab&array&c&j&Low&Bound&Ms&Ak&Table&A&Nl&I&J& ->)G Nz Tick Iter.
assert(Lt:j<w2n c)by exact(Ylr0 s(Var Local(strlit "nkeys"))j c w I Nl J G Nz).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd3O start(dec_clock s)u tab array(w2n c)j M Base At Ms Ak Low Table A I Lt(Bound ltac:(lia))Iter)as(AkU&IU&Layout&_).
exists(w2n c-(j+1));split;[lia|].
exists tab,array,c,(j+1);split;[exact Low|split;[exact Bound|split;[exact(YQ _ _ _ _ Iter Ms)|split;[exact AkU|split;[right;exact Layout|]]]]].
split;[unfold Ya;rewrite(QaP.Ybk(strlit "al_keys")Yd3G eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaP.Ybk(strlit "nkeys")Yd3G eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact IU|split;[lia|reflexivity]].
Qed.
Lemma YlrB(u:St):reached QG.entry_call start Yd3D u ->exists n,n<=QduW.slot_room/\slot_state(set_var(strlit "i")(ValWord(n2w 0))u)n.
Proof.
intros U.
destruct(QduW.slots_count start Counts u ltac:(rewrite(proj2(proj2(proj2 loops_same)));exact U))as(c&Nl&Le).
destruct(YeF _ _ _ _ _ _ Ylqp(proj1 M)U)as(s&Site&Construct).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ M U)as Mu;pose proof(proj1 Ms)as C.
destruct(Ylqq start s M Base Arrays Site)as(aa&Aa&Table).
destruct(YeF _ _ _ _ _ _ Ylqf(proj1 M)Site)as(fields&At&Prefix).
destruct(YemP start fields M Base Keys At)as(keys&k&stop&Key&Nk&Limit&Hp&Room).
assert(Cast:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
destruct(Ylqh fields s keys(n2w k)stop(path_mapped _ _ _ _ M At)Hp ltac:(rewrite Cast;exact Room)Key Nk Prefix)as(Ks&Ns&storage&H&Bound).
destruct(Yd3M start s Ybdx M Base eq_refl Site)as(tab&Ht&Low&Top&Al).
assert(tab=storage)by(unfold Yo in H;rewrite Ht in H;injection H as<-;reflexivity);subst tab.
destruct(Yd3F s u aa storage Ms Ht Low Top Al Table Aa Construct)as(_&Ak&an&ao&ac&sk&sn&so&Fresh&Empty&Back&_).
assert(Ku:Ya u(strlit "al_keys")keys)by(unfold Ya;rewrite(Yl6 _ _ _ _(strlit "al_keys")s u Ylqp eq_refl C Construct);exact Ks).
assert(Nu:Ya u(strlit "nkeys")(n2w k))by(unfold Ya;rewrite(Yl6 _ _ _ _(strlit "nkeys")s u Ylqp eq_refl C Construct);exact Ns).
assert(Eq:(n2w k:word 64)=n2w c)by exact(Ylr2 u _ _ _ Nu Nl).
exists(w2n(n2w k:word 64)-0);split;[rewrite Eq,w2n_n2w,N.sub_0_r;eapply N.le_trans;[apply N.Div0.mod_le|exact Le]|].
exists storage,keys,(n2w k),0;split;[exact Low|split;[intros _;lia|split;[exact Mu|split;[apply Yat;[discriminate|exact Ak]|split;[left;exists sk,sn,so;exact(conj Fresh(conj Empty Back))|]]]]].
split;[apply Yat;[discriminate|exact Ku]|split;[apply Yat;[discriminate|exact Nu]|split;[apply YaS|split;[lia|reflexivity]]]].
Qed.
Lemma YlrC(s:St):reached QG.entry_call start storage_loop s ->exists n,n<=QduW.slot_room/\slot_state s n.
Proof.
refine(YkOs QG.entry_call start storage_guard Yd3G(fun s=>exists n,n<=QduW.slot_room/\slot_state s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(QduW.slots_entry start M q u x R E No)as(_&y&Ry& ->).
rewrite(proj2(proj2(proj2 loops_same)))in Ry;exact(YlrB y Ry).
- intros x w t r Rx(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfQ _ YlrA _ _ _ Run)]);subst r.
destruct(slot_next x t n w Rx I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
Definition YlrD:=YI storage_loop+(YI storage_loop+round_fee)*QduW.slot_room+12*251658241.
Theorem YlrE fail:Yb2 QG.entry_call start Yd3G fail ->Yb2 QG.entry_call start storage_loop(YlrD+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(YlrC s R)as(n&Le&I).
set(inv:=fun x m=>slot_state x m/\reached QG.entry_call start storage_loop x).
assert(Bound:k<=YI storage_loop+(YI storage_loop+round_fee)*n+fail+12*room s).
{ refine(Ylqx 12 storage_guard Yd3G inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(tab&array&c&j&Low&_&Mx&Ak&Table&_).
pose proof(YfQ _ YlrA _ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YfJ 12(dec_clock x)Yd3G round_fee).
{ rewrite(proj2 bodies_same);exact(Ylqz(dec_clock x) (strlit "ak")Yuk tab(proj2 keys_small)Mx Ak(Ylqu(dec_clock x)tab Low Table)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(slot_next x u m w Rx Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(tab&array&c&j&Low&_&_&_&Table&_).
pose proof(Ylqv s tab Low(Ylqu s tab Low Table))as Rs.
unfold YlrD;nia.
Qed.
End Warm.
 
Theorem YlrF:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Ybvl start/\YemO start).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YkOo))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
cbv zeta;set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yng u ->Yo u array ->YhoM u array).
{ intros u array Ru Hp;apply(YkOp 2 start u array);refine(Rows0(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
apply(YgQJ start M B).
- intros u array Ru Hp;destruct(Rows u array Ru Hp)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
exists n,be,key;repeat(split;[assumption|]);intro Pos;destruct(Data Pos)as(tx&records&Tx&In&_);exists tx,records;auto.
- intros u tx n Ru Tx Nal Pos Small.
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&_).
destruct(Rows u array Ru H)as(n' &be&key&Nal' &Small' &_&_&_&_&Data).
assert(n'=n)by(pose proof(f_equal w2n(Ylr2 u _ _ _ Nal' Nal))as Eq;change(dimword 64)with 18446744073709551616 in*;rewrite !w2n_n2w,!N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);exact Eq);subst n'.
destruct(Data Pos)as(tx' &records&Tx' &_&Field&Wide).
assert(tx'=tx)by(unfold Ya in Tx,Tx';rewrite Tx in Tx';injection Tx' as<-;reflexivity);subst tx'.
exact(conj Wide Field).
Qed.
Definition YlrG:N:=Eval vm_compute in Ylr8.
Definition YlrH:N:=Eval vm_compute in YlrD.
Example totals:Ylr8=YlrG/\YlrD=YlrH.
Proof. vm_compute;split;reflexivity. Qed.
Example rows_same:QdLm.warm_body=Ybdw/\QdLm.YkYZ=Yd3G.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YlrI:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall row,
(Yb2 QG.entry_call start QdLm.warm_body row ->Yb2 QG.entry_call start QdLm.warm_loop(YlrG+row)) /\
(Yb2 QG.entry_call start QdLm.YkYZ row ->Yb2 QG.entry_call start QdLm.YkYa(YlrH+row))).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ QduW.covered_row_counts YlrF)))).
intros input ctxt s0 k(D&Facts&Counts&Arrays&Keys);cbv zeta in*.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
intro row;rewrite(proj1 rows_same),(proj2 rows_same),(proj1 loops_same),(proj1(proj2 loops_same)),<-(proj1 totals),<-(proj2 totals).
split;intro Row;[exact(Ylr9 _ M B Arrays Counts row Row)|exact(YlrE _ M B Arrays Counts Keys row Row)].
Qed.
End Qduh.

Module Qdui.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qf0 QPe QNL Qsx QaO Qad Qae QQ QZ QaK QaG QY QT QN Qbf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YlrJ {F}(s:state 64 F)l(P:footprint)n cap:=exists hp data,
Yo s hp/\Yfa s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\
w2n data+8*cap<=w2n hp<=w2n Yz/\forall a,P a ->
w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem YlrK {F}(s z t:state 64 F)l P n cap key e rv value:
mapped s ->YlrJ s l P n cap ->
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
YlrJ t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMm s l P).
{ apply(YdWE s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(YeB0(YLy s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdWF s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbH writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yab hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yab hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yab hp(n2w(8*cap*2))),base;split.
+unfold Yo;rewrite(proj2(Ybj _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold Yfa,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End Qdui.

Module Qduj.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaE Qat Qc7.
Local Opaque source_work.
Theorem YlrL {F}(s t:state 64 F)l data n cap esz rv:
Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
forall k,source_work YI(Yh guestFn_lst_push)s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite Ybb in W.

destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsZ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsZ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold Yh,guestFn_lst_push in W;cbn[work_layer panLang.body]in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn[evaluate_body eval]in W;rewrite Ne,Ce in W;cbn[ValWord word_cmp]in W;rewrite Low in W.
rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
rewrite Ne in W;cbn[ValWord]in W;rewrite Low in W;cbn[negb ValWord]in W.
repeat rewrite(proj2(bool_decide_spec _)eq_refl)in W.
cbn[negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as<-;vm_compute;discriminate.
Qed.
End Qduj.

Module Qduk.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD Qdui Qduj QaE Qat Qc7.
Local Opaque source_work.
Lemma YlrM {F}(s t:state 64 F)bo l(P:footprint)n cap k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yan s bo 40 l ->YlrJ s l P n cap ->evaluate(YvC,s)=(None,t) ->
source_work YI YvC s=Some k ->n<cap ->k<=1200.
Proof.
intros M Bo(Dom&Ptr)Live Run W Small.
pose proof(YHU _ _ _ _ _ _ _ Run)as Tick.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(YZO false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtD _ _ _ _ Store)as(v&Val).
destruct(Yg0 _ _ _ Val)as[w ->].
destruct(YdVd false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YKW s _ _ _(Ydx s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Yba(strlit "bo")(YQE false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Ybb in W;unfold YvC in W;cbn[work_layer]in W;unfold Yih in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp&data&H& (B&Len&K) &Pos&Size&Head& (End&Lim) &_).
assert(Fit:cap<dimword 64)by(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(YaN YI(Yh guestFn_lst_push)(YLy s l))as(j&J).
pose proof(YlrL(YLy s l)z l data(n2w n)(n2w cap)(n2w 8)rv eq_refl eq_refl B Len K
ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia)Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold YjB,Yp7,Qc2.YAz in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(YaN YI p st)as[h A];rewrite A in W;rewrite Ybb in A;cbn[work_layer]in A;
lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold YjB,Yp7,Qc2.YAz in A;cbn[option_map]in A;apply same in A;rewrite<-A in W;unfold YjB,Yp7,Qc2.YAz in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End Qduk.

Module Qdul.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD Qdui.
Theorem YlrN {F}(s t:state 64 F)bo l(P:footprint)n cap:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yan s bo 40 l ->YlrJ s l P n cap ->evaluate(YvC,s)=(None,t) ->
YlrJ t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(YZO false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtD _ _ _ _ Store)as(v&Val).
destruct(Yg0 _ _ _ Val)as[w ->].
destruct(YdVd false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YKW s _ _ _(Ydx s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Yba(strlit "bo")(YQE false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YlrK s z mid l P n cap(YHR false)(Y5O false)rv w M Live Call Val Store)as After.
destruct(YcX _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End Qdul.

Module Qdum.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QAp QdLJ Qzh QdLK QdLk Qam QEA QdMh Qld QduZ QOT QbS.
Definition YlrO:N:=Eval vm_compute in match YdJ YkVE YvC with Some k=>k|None=>0 end.
Print YlrO.
Lemma YlrP F:@Ycm F YI YvC YlrO.
Proof. exact(Ye6 _(YkVH F)YvC YlrO ltac:(vm_compute;reflexivity)). Qed.
End Qdum.

Module Qdun.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD Qdui Qduj QaE Qat Qc7.
Local Opaque source_work.
Import Qduk Qdul Qdum QdTb Qi0.
Definition YlrQ n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition YlrR:N:=250000000000000.
Lemma YlrS {F}(s:state 64 F)l P n c:YlrJ s l P n c ->
0<c/\n<=c/\c<400000000/\N.log2 c<64.
Proof.
intros(h&data&_&_&Pos&Size&_&End&_).
change(w2n Yz)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem YlrT {F}(s t:state 64 F)bo l(P:footprint)r k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
Yan s bo 40 l ->YBP s l P ->evaluate(Ysw,s)=(r,t) ->
r<>Some TimeOut ->source_work YI Ysw s=Some k ->k<=YlrR.
Proof.
intros M Bo Cell Slot(hp&data&n&c&V)Run NT W.
set(I:=fun(u:state 64 F)(v:N)=>exists i d,mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yan u bo 40 l/\YlrJ u l P i d/\v=YlrQ i d).
assert(Init:I s(YlrQ n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold Ysw in Run,W.
enough(B:k<=4+YlrO+YlrQ n c)by(unfold YlrR,YlrO,YlrQ in*;lia).
refine(Yl5G YI _ YvC I YlrO _(YlrQ n c)s r t Init Run NT k W).
intros x m v out z(i&d&Mx&Bx&S&Live& ->)G NZ Tick E Good j J.
pose proof(YlrP F(dec_clock x)_ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(YEd YvC eq_refl _ _ E)|].
destruct(YlrN(dec_clock x)z bo l P i d Mx Bx S Live E)as(New&Kept).
exists(YlrQ(i+1) (if i<?d then d else 2*d)).
assert(Next:I z(YlrQ(i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(YQ _ _ _ _ E Mx)|split].
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")Ynq YvC=true)_ _ E);exact Bx.
- split;[split|split].
+rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+unfold Yj;rewrite Kept by exact Cell;exact(proj2 S).
+exact New.
+reflexivity. }
change(YI(While(panLang.Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "nl")))YvC))with 4.
destruct(YlrS _ _ _ _ _ Live)as(Pos&Le&Top&Bits).
split;[|split;[exact Next|]].
all:unfold YlrQ,YlrO in*;
destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(YlrM(dec_clock x)z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End Qdun.

Module Qduo.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
Import QduW Q38 Q0F QdNX.
Definition YlrU(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") &&bool_decide(n=strlit "nal")|_=>false end.
Definition YlrV:=Seq YTe YuR.
Definition YlrW:=Dec(strlit "i")One(panLang.Const(n2w 0))YlrV.
Lemma YlrX:
(forallb(YqF YlrU Ymj)(functions guestAst)=true/\YeZ(YiZ YlrU)QG.entry_call=[YlrV;YTe]) /\
YpH(heads YlrU)YlrW/\YlrU YTe=true/\YeZ YlrU QG.entry_call=[YTe].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlrY:YkYM(heads YlrU)YlrV YCZ Yng/\
spine_slot(heads YlrU) (strlit "nal")YWU=true/\heads YlrU Yng=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma YlrZ q u s:reached QG.entry_call start q u ->child_run q u YTe s ->q<>YTe ->
Ya s(strlit "i") (n2w 0) /\exists n,Ya s(strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct YlrX as((D&Only) &Par&Hit&_).
pose proof(YkYS YlrU u s q _ D(YP _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc5 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YlrV in Edge;inversion Edge;subst;reflexivity).
destruct YlrY as(A&B&C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(Yki _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
unfold YlrW in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;apply YaS.
Qed.
Theorem Ylra row:Yb2 QG.entry_call start YIc row ->
Yb2 QG.entry_call start YTe(scan_cost(below(strlit "i")YkYX)YIc row address_limit).
Proof.
change YTe with(While(below(strlit "i")YkYX)YIc).
apply YkOt;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nal")YIc st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YlrZ q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End Qduo.

Module Qdup.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QUp Qak QcX Qa0 QbL Qip Qjr Qit QRJ QbW Qat QcV QbS.
Definition dst:=YdLC(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):
evaluate(YdLD,s)=(None,t) ->
exists data i,Ya s(strlit "stable_lp")data/\ Ya s(strlit "i")(n2w i).
Proof.
unfold YdLD;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(YdLC(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold YdLC in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qi0 QaT QG.
Definition remaining {F}(s:state 64 F):N:=
match eval s dst with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(YdLF,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(Ya4 _ _ _ _ Run)as(u&Put&Step).
destruct(destination _ _ Put)as(data&i&D&I).
destruct(YtD _ _ _ _ Put)as(v&V);destruct(Yg0 _ _ _ V)as[w ->].
destruct(YbH _ _ _ _ _ _(YdLI s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YB5 in Domain as(_&Limit).
destruct(YcX _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybj _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybd _ _ _ _ Iu)in A;injection A as<-.
unfold remaining,dst;rewrite(YdLI s _ data i D I).
erewrite(YdLI _ _ data(i+1)).
- replace((i+1)*8)with(i*8+8)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn[ValWord]. rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D].
- rewrite<-word_add_n2w;apply YaS.
Qed.
Definition row_fee:=Eval vm_compute in match YdJ(fun _=>None)YdLF with Some n=>n|None=>0 end.
Lemma Ylrb {F}:@Ycm F YI YdLF row_fee.
Proof. apply(Ye6(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ylrc:N:=YI YdLG+(YI YdLG+row_fee)*33806089705.
Lemma Ylrd {F}:@Ycm F YI YdLG Ylrc.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold YdLG in Run,W.
refine(N.le_trans _ _ _(Ynt YI _ YdLF
(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Ylrb(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YEd YdLF eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YQ _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Ylre(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(Store _ _)_)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:YeZ Ylre QG.entry_call=[YdLG].
Proof. vm_compute;reflexivity. Qed.
Print Ylrc.
End Qdup.

Module Qduq.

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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 QUS Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QdNX QduW QduZ.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")YkYX)YXu copy_row address_limit.

Definition warm_price:N:=Eval vm_compute in Qduh.YlrG+warm_row.
Definition slots_price:N:=Eval vm_compute in Qduh.YlrH+Ykng.
Print warm_price.
Print slots_price.
Import Qdun QOT QbW Qat QJ Qduo Q38 Q0F.
Definition Ylrf:=Eval vm_compute in match YdJ(fun _=>None)YIc with Some n=>n|None=>0 end.
Lemma Ylrg:YdJ(fun _=>None)YIc=Some Ylrf.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylrh {F}:@Ycm F YI YIc Ylrf.
Proof. apply(Ye6(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact Ylrg]. Qed.
Definition Ylri:=Eval vm_compute in scan_cost(below(strlit "i")YkYX)YIc Ylrf address_limit.
Import Qdup.
Definition tx_loops:=[(Ylre,Ylrc);(YlrU,Ylri);(copy_mark,QduX.YlqT);(inner_mark,YkYH);(YkYl,Ykni);(warm_mark,warm_price);(YkYU,slots_price);(log_mark,YlrR);(YkYn,Yknj)].
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yja YqS message_rows row_table row_price YMs YeZ tx_loops copy_price warm_price slots_price Ykni Yknj.
Theorem tx_loops_ok(Warm:forall row,
(Yb2 QG.entry_call start QdLm.warm_body row ->Yb2 QG.entry_call start QdLm.warm_loop(Qduh.YlrG+row)) /\
(Yb2 QG.entry_call start QdLm.YkYZ row ->Yb2 QG.entry_call start QdLm.YkYa(Qduh.YlrH+row))):row_counts start ->YkYx start Yknc ->List.Forall(YbV QG.entry_call start)YqS ->
Yb2 QG.entry_call start Ysw YlrR ->Y9N QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(YHM QG.entry_call start YqS G)as E.
destruct Yknp as(R1&R2&R3&R4&R5);destruct Yknq as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:Y9N QG.entry_call start Yknf).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(Yko0 start _ _ _(proj1 M)S1(Yfi _ _ _ _(YkYK _))). }
assert(Empty:Y9N QG.entry_call start[])by apply List.Forall_nil.
pose proof(YWi QG.entry_call start Yknf _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YWi QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YWi QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YWi QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YWi QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)stable_origin(Yfi _ _ _ _ Ylrd))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M) (proj2(proj2(proj2 YlrX))) (Ylra start M Counts _(Yfi _ _ _ _ Ylrh)))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)S3(QduY.YlqY start M Counts))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)S1(Yfi _ _ _ _(YkYK _)))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)S6(YkYw start M _ B4))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)S4(proj1(Warm warm_row)B2))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)S5(proj2(Warm Ykng)B3))|].
apply List.Forall_cons;[exact(Yko0 start _ _ _(proj1 M)S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(Yko0 start _ _ _(proj1 M)S7(YkYy start M Yknc _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End Qduq.

Module Qdur.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE.

Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Qbh Q0V Qcpn Q9l QcqQ QVf QeM QeO QiJ Qfm Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl QZ5 QbA Qao QrX QaO Qbl Qdh Qp4 QaH Qft QfO Qcs QbN.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Qdx QaG Qac QaK Qax QzU QW5 QM2 QOT QQD QLm QcGr QXr QVf QW3 Qel Qcb Qak QZG QBL QaN Qka QcY QYP QKD QQf Qsx Qf0 QaD Qa0 QcmU QcG QZS QXe Qcpq Qcpp QcqO.

Import QdNT QdNU Qko QnM QdMy QdMk.

Import QcqE QcqK QcqN QcqA QcqM.

 

Import Qdun Q1Z Q9l QZp QOT QKD QaE Qat Qc7 QYP Qi0.
Local Opaque source_work.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyX bo rcs j).
Local Abbreviation Inv0:=(YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhl:=(Yhl bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKA O item bs arr tx msg Yhl.
Hypothesis Facts:YjBQ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside Yhl a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside Yhl a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
Yan s bo 40 l ->YBP s l P ->reached Ysw s q u ->YPA q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yan u bo 40 l/\YBP u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Ysw in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya2 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YPA outside_transaction q1=true).
{ unfold YvC in E1;inversion E1;subst;[eapply Yeq;[exact Closed|exact(proj1 M:code(dec_clock s)=Yi)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaT _ _ Closed _ _ _ _(Yfb _ _ _ _(proj1 M:code(dec_clock s)=Yi)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(YvC,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
destruct(YfFE(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);
refine(IH(clock z)ltac:(lia)z(YQ _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Ynq YvC=true)_ _ Run);exact Bo0
|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(YvC,_)=(Some panSem.Continue,_) |- _=>exact(YEd YvC eq_refl _ _ H)end.
Qed.
Lemma Ylrj z hp u:Inv0 z ->reached Yb0 caller receipt_rows z ->Yo z hp ->
reached receipt_rows z YvC u ->
exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YBP u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_&No).
destruct(Ya2 _ _ _ _ Inside)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(YaT _ _(proj1 raw_push_closed)_ _ _ _(Yfb _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }

pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Yc0 z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb0 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj8v Yb0 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhl b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc0 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhl raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhl rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhl stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhl sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YXA O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8l O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YMO O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhl bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Ya9 start ws.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QdMj.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdMj.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).

Lemma row_at u:reached Yb0 caller YvC u ->
exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YBP u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y2O YsK YPA outside_transaction(proj1 raw_push_closed)_ _(proj1 raw_loop_receipt_path)caller u YvC(proj1 Mc)At eq_refl)as(z&Path&Inside).
pose proof Storage as St.
pose proof(YjBr O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr&_&Early0&_).
assert(B:Before z).
{ refine(YknL YWY before_leaf YsK YWX Yb0 caller Before(proj1 Mc)
(Yj8z O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(Yj91 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0)
(Yj93 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)
Yb0 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(Yj95 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }

destruct St as(_&Fre&_&Rows&_).
destruct(Yj8n O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp&H&_).
exact(Ylrj O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B(cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End Qdur.

Module Qdus.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE.

Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk QdNS QdMy QnM Q7Z QdNT QdNU QdNV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdur Qdun QOT QZp QdNX Qko QaE Qat Qc7 QVf QQD Qbr QAV Qka QM2 Qax QaO QaH QKD.
Definition Ylrk:=match enclosing_on_spine YsK YPA Y9U Yeu with Some p=>p|None=>panLang.Skip end.
Definition Ylrl:=match Ylrk with Seq _ q=>q|_=>panLang.Skip end.
Example YleL:enclosing_on_spine YsK YPA Y9U Yeu=Some Ylrk/\
spine_clear YIW YsK Yeu=true/\
Ylrk=Seq Ysw Ylrl/\excludes_site YPA Y9U Ylrl=true/\
forallb(YaG YPA Y9U)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message YPA(fst(snd(snd item))))(functions guestAst)=true/\
owned after_message YPA QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:YeZ after_message QG.entry_call=[Yeu].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start YvC u ->
exists caller,reached QG.entry_call start Yeu caller/\reached Yeu caller YvC u.
Proof.
intros M At;destruct(YknD after_message YPA(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At(eq_refl:YPA YvC=true))as(o&x&O&Ro&Inside).
pose proof(Yc5 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.

Lemma Ylrm(caller u:S):mapped caller ->reached Yeu caller YvC u ->reached Yb0 caller YvC u.
Proof.
intros M A;destruct YleL as(L&Clear&B&Off&Cl).
destruct(Y2O YsK YPA Y9U Cl _ _ L caller u YvC(proj1 M)A eq_refl)as(w&Path&Inside).
pose proof(YknR YIW YsK _ w _ caller Path Clear eq_refl)as P1.
apply(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark YIW].
destruct(Ya2 _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply Yn;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(YaT _ _ Cl Ylrl x YvC u(Yfb _ _ _ _(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))Edge)Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem Ylrn input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YkhX start lower ->
forall u,reached QG.entry_call start YvC u ->exists bo raw(Q:footprint),
Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YBP u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller&At&Inside).
destruct(YkiE start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&
(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&
World&Layout&Storage&Pk&_&_) &_&_).
rewrite<-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk _ u(Ylrm caller u(path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem Ylro:YjF Ysw YlrR.
Proof.
refine(YkhR 14 _ _ _).
- refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(Ylrn input ctxt s0 k 0 D(fun p s r t A E=>YkhS 14 s0 k p s r t Late A E)
U1 P1(YkhZ input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold Ysw in J;rewrite Ybb in J;cbn[work_layer]in J;unfold Yao in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;
try solve[injection J as<-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as<-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as<-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V(dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(YlrT s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End Qdus.

Module Qdut.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj QVj QU QdPm QdPn QaL Qdk Qtm Qd5w QcU9 QdPo QdQ2 QdQB QdmI QdmP QdmR QdmS QdmV QdmZ QdmO QdWt QdmW.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem Ylrp:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(YbZ _ _ _(YaA _ _ Yc3 YlE5)).
intros input ctxt s0 k((M&_) &A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(YbZ _ _ _(YaA _ _(YaA _ _ Yc3 Ylg3)
(YaA _ _ Ylg4(YaA _ _ covered_creation_finish(YaA _ _ Depth
(YaA _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M&_) &Driver) &V&F&D&N&C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _ Call
(YaA _ _ Ylg0(YaA _ _(Ylfy false)(YaA _ _ Ylg2(Ylfy true))))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
Qed.
End Qdut.

Module Qduu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK3 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaK1 QaK5 QaG4 Qa7y Qa7z QG QbW QxH QGz QhL QbS QdLR QbL Qc7 QaE.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qds QU Qcpt Qcpu QpD QvA Qcps QdLS Qb8p Qbz.
Local Abbreviation Yb0m:=(Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match YdJ(fun _=>None)Yj9i with Some n=>n|None=>0 end.
Lemma prefix_round_checked:YdJ(fun _=>None)Yj9i=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@Ycm F YI Yj9i prefix_round.
Proof. apply(Ye6(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(Yj9i,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(YfQ Yj9i eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F)i:Ya s(strlit "i")i ->evaluate(Yj9i,s)=(None,u) ->Ya u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(Yary(strlit "i")Yj9i 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qjd.
Definition Ylrq {F} bound(s:state 64 F) (m:N):=mapped s/\exists i n,Ya s(strlit "i")i/\Ya s(strlit "n")n/\w2n n<=bound/\w2n i<=w2n n/\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound(s:state 64 F)n:mapped s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->
Qc9.YbL s(While Yb0m Yj9i) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:Ylrq bound s(w2n n-w2n(n2w 0:word 64)))by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64))with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _(Ynt YI Yb0m Yj9i(Ylrq bound)prefix_round _ _ _ _ _ S0 E NT k W)_).
- intros a m v res u(Ma&i&x&Ai&An&Bx&Ix& ->)G Nz Pos Run Ok.
pose proof(Yekl a(Var Local(strlit "i")) (Var Local(strlit "n"))i x Ai An)as D.
pose proof(Yekj(w2n i)(w2n x)ltac:(lia)ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as<-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work(dec_clock a)res u j(Ma:mapped(dec_clock a))Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64))with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(YQ _ _ _ _ Run(Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step(dec_clock a)u i Ai Run)|split;[|repeat split;lia]].
unfold Ya;rewrite(Ybk(strlit "n")Yj9i eq_refl(dec_clock a)u _ Run I);exact An.
- change(YI(While Yb0m Yj9i))with 4;change(w2n(n2w 0:word 64))with 0;nia.
Qed.

Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Qc9.YbL(set_var k v s)q n) ->Qc9.YbL s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(YqP k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Definition Ylrr:N:=200000000000.
Theorem YkSH {F}(s:state 64 F)logs:mapped s ->Ya s(strlit "logs")logs ->Ynd s logs<=4294967296 ->
Qc9.YbL s(Yh guestFn_logs_encoded_bound)Ylrr.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd s _ _(n2w 8)L)(Qbz.loaded_word _ _)Nread)as NE.
change(n=ValWord(Yaa(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as<-.
refine(Yzh _ _ _ _ 5 _ _).
+refine(prefix_scan_work 4294967296 _(Yaa(memory s)logs 8)_ _ _ Small(N.le_refl _)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+intros w _ a b j _ _ J;rewrite Ybb in J;cbn[work_layer]in J;injection J as<-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma Ylrs {F} key sh f args tail a b(s:state 64 F)vs:
extra.OPT_MMAP(eval s)args=Some vs ->
(forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->
Qc9.YbL(set_locals ls(dec_clock s))p a/\
forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->Qc9.YbL(set_locals(locals s|+(key,v))u)tail b) ->
Qc9.YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs)as[[p[ls rt]]|];[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res u]eqn:R.
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI p(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Paid res u j R ok J)as body_bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaN YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;
pose proof(Cont _ _ eq_refl o final z T good H)end.
injection W as<-;lia.
Qed.
End Qduu.

Module Qduv.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk QduF QduH QdN6 QdMh Qld Qrp QEA QbS QkJ QEM Qam Qck Qax Qbk QaT Qao Qaa Qko Qa7 QAV Qbr QdI9.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import QduI Qduu Qat Qcpu Qcq0 QzU QcqC.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match Ymv(Yja receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YI enc+(Ylrr+rest_price).
Lemma receipt_computed:Ymv(Yja receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qc9.YbL t(Yh guestFn_logs_bloom)56000000000000000000) ->
Yb2 enc en rest rest_price.
Proof.
intro Bloom;refine(YWv enc en _ 2(YHM enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Yfi,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YDK en logs safe ->
Yb2 enc en rest rest_price ->Qc9.YbL en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Ylrs(strlit "bound")One(strlit "logs_encoded_bound")_ rest Ylrr rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1j en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YkSH entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(Yj9q entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YQ _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:YjF enc receipt_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YkiV Yc3 YfK)));intros input ctxt s0 k(Facts&Callers).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdX7 caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.


Print receipt_price.
End Qduv.

Module Qduw.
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
Import Parameters SourceSemantics.
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import Qax QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qab Qam Qko QvF QcU Qeq Qdx Qft Ql3 QcY QaS QgS Qck QcP QaeK QQw Qll QUp Qak QcX Qa0 QbL Qip Qjr Qit QRJ QbW Qat QcV QbS Qi0 QaT QG QvA Q2U QdLY.
Definition Ylrt:exp 64:=Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))].
Definition ns_row:prog 64:=(Dec(strlit "ns")One(panLang.Load One(Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))]))
(Seq
(Assign Local(strlit "access_list_cost") (Op Add[(Var Local(strlit "access_list_cost")); (Op Sub[(panLang.Const(n2w 3000)); (panLang.Const(n2w 100))]); (Panop Mul[(Var Local(strlit "ns")); (Op Sub[(panLang.Const(n2w 2100)); (panLang.Const(n2w 100))])])]))
(Seq
(Assign Local(strlit "tokens_in_access_list") (Op Add[(Var Local(strlit "tokens_in_access_list")); (panLang.Const(n2w 80)); (Panop Mul[(Var Local(strlit "ns")); (panLang.Const(n2w 128))])]))
(Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition Ylru:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))ns_row.
Lemma Ylrv {F}(s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn[eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->
exists data i,Ya s(strlit "recs")data/\ Ya s(strlit "i")(n2w i) /\ ordinaryDomain(data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold Ylrt;destruct(eval s(panLang.Load One Ylrt))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s Ylrt=Some(ValWord q)).
{ exact(Ylrv _ _ _ L). }
destruct A as(q&Q);pose proof(YkVV s _ _ _(proj2 M)Q L)as D.
unfold Ylrt in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite<-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as<-;exact D.
Qed.
Lemma Ylrw {F} (s:state 64 F)data i:
Ya s(strlit "recs")data ->Ya s(strlit "i")(n2w i) ->
eval s Ylrt=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold Ylrt;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=
match eval s Ylrt with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data&i&D&I&Dom).
apply YB5 in Dom as(_&Limit);change heapEnd with 33806089704 in Limit.
pose proof(Yary(strlit "i")ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[YuV]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:Ya t(strlit "recs")data).
{ unfold Ya;rewrite(Ybk(strlit "recs")ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(Ylrw s _ _ D I),(Ylrw t _ _ K Nxt).
replace((i+1)*24+16)with(i*24+16+24)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match YdJ(fun _=>None)ns_row with Some n=>n|None=>0 end.
Lemma Ylrx {F}:@Ycm F YI ns_row row_fee.
Proof. apply(Ye6(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ylry:N:=YI Ylru+(YI Ylru+row_fee)*33806089705.
Lemma Ylrz {F}:@Ycm F YI Ylru Ylry.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s Ylrt)as[[[a]| |]|];lia).
unfold Ylru in Run,W.
refine(N.le_trans _ _ _(Ynt YI _ ns_row
(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Ylrx(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x Ylrt)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YEd ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YQ _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Yls0(p:prog 64):bool:=match p with While(Cmp asm.Lower _(Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma Yls1:YeZ Yls0 QG.entry_call=[Ylru].
Proof. vm_compute;reflexivity. Qed.
Print Ylry.
End Qduw.

Module Qdux.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QkJ Qul.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Import QxB QdLB QNX QdLJ QdLk.
Definition Yls2:N:=1000+100*Yi7.
Theorem Yls3 F:@Ycm F YI(Yh guestFn_count_tokens_in_data)Yls2.
Proof.
refine(YkSa[]40 _[strlit "p";strlit "n"]_(specs_nil)_).
intros vs w kx Sh Hx;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?],b as[[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold Yls2,Yi7 in*;try solve[apply Hx;nums].
1:apply(Yfk(fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=Ypl(w2n p)0(w2n c) /\a<=100+100*w2n c));
[eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;nums]|].
1:{ intros l w2 a(c&z& -> &Le&Co);pose proof(YkRM(w2n p)(w2n c)(Ymu p)(N.lt_le_incl _ _(Ymu c)));unfold Yi7 in*;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ymu n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=Ypl(w2n p)0(w2n c+1))by(apply Yc5J;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End Qdux.

Module Qduy.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QG Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D Qbc QzH Qaw QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY QaE Qqo Qc7 Qnn Qbm QDS Qiu QnH Qc4 QaJ Qgw Qa4 QfU Qu5 QbW Qat QN QT QU QQ QaX QJ QAQ Qvl QbK QhI QkL QNi Qpw Qyf QmM QxR Qyc QwV QJu Qrp QB5 QsL QeM QeO Qlh QdMK QNI QyV QdML QdMb QEM QcV QbS QEA QdLi QdL9 QdME QdMc QdLK QdLk QdMa QdMe QoW QkJ Qc2 QK9 QtV QxY Qfp Qld Qdme Qdmf QdMh QUS.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qdmg QTW QdWg QG Qaa Qdmi Qduw Qdux QdNX QdN8.
Definition Yls4:=(strlit "count_tokens_in_data",Yls2)::YlgJ.
Definition Yls5:=[(Yls0,Ylry)].
Definition Yls6:=YMs Yls5(Yja Yls4)(Yh guestFn_calculate_intrinsic_cost).
Definition Yls7:N:=Eval vm_compute in match Yls6 with Some v=>v|None=>0 end.
Lemma Yls8:Yls6=Some Yls7.
Proof. vm_cast_no_check(eq_refl(Some Yls7)). Qed.
Definition Yls9:=Eval vm_compute in signing_step((strlit "calculate_intrinsic_cost",Yls7)::Yls4)(strlit "validate_transaction").
Lemma validated:signing_step((strlit "calculate_intrinsic_cost",Yls7)::Yls4)(strlit "validate_transaction")=Yls9.
Proof. vm_cast_no_check(eq_refl Yls9). Qed.
Theorem YlsA {F:Type}(start:state 64 F)q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall(YbV q x)YlgJ ->List.Forall(YbV q x)Yls9.
Proof.
intros M R G.
assert(T:List.Forall(YbV q x)Yls4).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _<- _.
exact(Yfi _ _ _ _(Yls3 F)). }
rewrite<-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YWi _ _ _ _(YHM _ _ Yls4 T)_ _ _ Yls8).
unfold Yls5;constructor;[|constructor].
intros p H;refine(Yknv _ _ _ _ R _ _ _).
exact(Yko0 start _ _ _(proj1 M)Yls1(Yfi _ _ _ _ Ylrz)p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 Yls9).
End Qduy.

Module Qduz.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
 
Import Q5E QduQ QduR QduS.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start Yng u ->0+1+1<=clock u ->Yo u array ->YlqL u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U0&P0).
destruct(Ycu _ _ _ U0 P0)as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YzK input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlqM input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,YkYM m goal YCZ Yng ->spine_slot m(strlit "nal")YWU=true ->
m Yng=false ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,YkYM m goal(Yfe "al_keys")YuR ->spine_slot m(strlit "nkeys")YuR=true ->goal<>YuR ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ YkOo covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yng u ->Yo u array ->YhoM u array).
{ intros u array Ru Hp;apply(YkOp 2 start u array);refine(Rows0(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkYN start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:YlqL u)by exact(Decoded(Yhw 2 u)array(Yos 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yng in P0.
inversion P0;subst;[exfalso;unfold Yng in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YWU _|-_=>
assert(Edge:child_run Yng u YWU(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))
by(unfold Yng;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwj u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yz)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&Floor&Wide&Field).
exact(YlqN u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(YkYN start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeF _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwm start u Yng M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=YkOq).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YemI u t array Cu H Fit Nal Way)|unfold YkOq;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(YemM u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path Slot);exact Kc.
+destruct(Ybwm start t YuR M B eq_refl At)as(keys&Pk&Low&High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YkOq in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold YkOq in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite<- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _=>
refine(YlqK t(set_var(strlit "al_keys")v(set_locals(locals t)mid))keys _ Kc Sm(path_mapped _ _ _ _ M At)Pk Low High _)
end.
eapply continuation_run;eauto.
Qed.
 
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYb(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYd(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkYa s ->q<>YkYa ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y63 YkYU YkYa)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYc(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y63 warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYe as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y63 copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYf as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y63 YkYU YkYa)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct YkYg as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Yb2 QG.entry_call start warm_body row ->
Yb2 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkYW)warm_body row(address_limit+1)).
Proof.
apply YkOt;[discriminate|exact(YkYi)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkYW in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdm(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkYW;cbn[eval OPT_MMAP];pose proof(YkYh x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:Yb2 QG.entry_call start YXu row ->
Yb2 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkYX)YXu row address_limit).
Proof.
apply YkOt;[discriminate|exact(YkYj)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nal")YXu st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYh x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:Yb2 QG.entry_call start YkYZ row ->
Yb2 QG.entry_call start YkYa(scan_cost(below(strlit "i")YkYY)YkYZ row slot_room).
Proof.
apply YkOt;[discriminate|exact(YkYk)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nkeys")YkYZ st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYh x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOq,slot_room in*;lia].
Qed.
End Loops.
End Qduz.

Module Qdv0.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
Import Qduz Q38 Q0F QdNX QdWm QdLB.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq
(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Local(strlit "tx")); (panLang.Const(n2w 256))])); (Panop Mul[(Var Local(strlit "j")); (panLang.Const(n2w 32))])])) (panLang.Const(n2w 1)))
(panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 88)))
panLang.Skip)
(Assign Local(strlit "j") (Op asm.Add[(Var Local(strlit "j")); (panLang.Const(n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition YlsB:=While(below(strlit "j")nb_exp)blob_row.
Definition YlsC(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(If _(panLang.Raise _ _)_)_)=>bool_decide(n=strlit "nb")|_=>false end.
Definition YlsD:=Eval vm_compute in List.hd panLang.Skip(YeZ(heads YlsC)QG.entry_call).
Definition YlsE:=Dec(strlit "j")One(panLang.Const(n2w 0))YlsD.
Definition YlsF(p:prog 64):bool:=match p with Dec _ _ _ a=>heads YlsC a|_=>false end.
Definition YlsG:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 6))nb_exp) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 87)))panLang.Skip.
Definition YlsH:=Seq YlsG YlsE.
Lemma YlsI:
(forallb(YqF YlsC Ymj)(functions guestAst)=true/\YeZ(YiZ YlsC)QG.entry_call=[YlsD;YlsB]) /\
YpH(heads YlsC)YlsE/\YlsC YlsB=true/\YeZ YlsC QG.entry_call=[YlsB] /\YpH YlsF YlsH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(YlsG,x)=(None,y) ->
exists n,Ya y(strlit "nb")n/\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y(fun m Z=>False_rect _(raise_ends _ _ _ _ Z))E)as(-> &w&G&H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _(H N))).
subst w;unfold nb_exp in G;cbn[eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(YkRR(n2w 6)n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma YlsJ q u s:reached QG.entry_call start q u ->child_run q u YlsB s ->q<>YlsB ->
Ya s(strlit "j") (n2w 0) /\exists n,Ya s(strlit "nb")n/\w2n n<=6.
Proof.
intros Ru Edge No.
destruct YlsI as((D&Only) &Par&Hit&_&Guard).
pose proof(YkYS YlsC u s q _ D(YP _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc5 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YlsD in Edge;inversion Edge;subst;reflexivity).
destruct(Yki _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
destruct(Yki _ _ _ _ _ Guard(proj1 M)Rx eq_refl)as(y&Ry&Body).
assert(L:exists n,Ya x(strlit "nb")n/\ w2n n<=6).
{ unfold YlsH in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n&B&Bound).
unfold YlsE in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;split;[apply YaS|].
exists n;split;[apply Yat;[discriminate|exact B]|exact Bound].
Qed.
Theorem YlsK row:Yb2 QG.entry_call start blob_row row ->
Yb2 QG.entry_call start YlsB(scan_cost(below(strlit "j")nb_exp)blob_row row 6).
Proof.
change YlsB with(While(below(strlit "j")nb_exp)blob_row).
apply YkOt;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdm(strlit "nb")blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YlsJ q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End Qdv0.

Module Qdv1.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QG Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D Qbc QzH Qaw QZ Qay Qap QaD Qdt Qak QaG QaK QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY QeX QmG Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QnV Qjo Qaa QbL Qbf QAM QnY QaE Qqo Qc7 Qnn Qbm QDS Qiu QnH Qc4 QaJ Qgw Qa4 QfU Qu5 QbW Qat QN QT QU QQ QaX QJ QAQ Qvl QbK QhI QkL QNi Qpw Qyf QmM QxR Qyc QwV QJu Qrp QB5 QsL QeM QeO Qlh QdMK QNI QyV QdML QdMb QEM QcV QbS QEA QdLi QdL9 QdME QdMc QdLK QdLk QdMa QdMe QoW QkJ Qc2 QK9 QtV QxY Qfp Qld Qdme Qdmf QdMh QUS.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qdmg QTW QdWg QG Qaa Qdmi Qduw Qdux QdNX QdN8 Qdv0 Qduy QbW Qat QcV QbS QdL8 QsD.
Definition row_fee:=Eval vm_compute in match YdJ(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Ycm F YI blob_row row_fee.
Proof. apply(Ye6(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YjS:=[(YlsC,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Definition YlsL:=YMs YjS(Yja Yls9)(Yh guestFn_check_transaction).
Definition YlsM:N:=Eval vm_compute in match YlsL with Some v=>v|None=>0 end.
Lemma YlsN:YlsL=Some YlsM.
Proof. vm_cast_no_check(eq_refl(Some YlsM)). Qed.
Definition YlsO:=(strlit "check_transaction",YlsM)::Yls9.
Theorem check_ok {F:Type}(start:state 64 F)q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall(YbV q x)Yls9 ->List.Forall(YbV q x)YlsO.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YWi _ _ _ _(YHM _ _ Yls9 G)_ _ _ YlsN).
unfold YjS;constructor;[|constructor].
intros p H;refine(Yknv _ _ _ _ R _ _ _).
destruct YlsI as(_&_&_&Only&_).
exact(Yko0 start _ _ _(proj1 M)Only(YlsK start M _(Yfi _ _ _ _ row_work))p H).
Qed.
Print YlsM.
End Qdv1.

Module Qdv2.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbc QzH QT Qaw QZ Qay Qap QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qac QbL.

Import QsZ QU QaD Qb4 Qx4 Qa0 QDK Q2E QEK Q2M Q2l QFC QFH QBZ QCP Q3C Q3v Q1U QWu Q3D Q3E.


Import QMN QSn QST Q0q Qc4 Qgk QhI QQp QmM Qfp Qdh QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QJ6 QWj QAG QXH.

Import Q4I.
Import panSem.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import Qfp Qvx Qae QbJ QXP QWD.
Import List.
Import words alignment.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG Qtl QdW7 Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.




Import QCa QB6 QCO Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam Q1N QEK Qld Q6p QFC Q54 QFH QCH QEi QDj Q4f Q6q Q6C Q55 QXQ Q56 QNI QY4 QJ6 Qde4 QWj QMN Qdei Q3e Qdej Qdek Q0q Q4s QZJ.

Import QXH Qde3 QMN QZJ Q5b QF6 QxY QwV Qpw Qyc QxR QA6 Qzh.

Import Q6T.
Import Base.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY Qc2 QZ3 QmH QxB QAp QAP.
Import Lia List.

Import Qit Qp1 QhI QmH Qzh QnU QbS QbW QkJ Qul QtG QfG Qei Qa1 QK8 Qjm QPz QsO QxA QRf QAp QxB QAP QKP Q4t QF6 QYl Qtl Qxn Q70.

Import Qdel.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Q14 QdLm.
Definition YlsP:=Yl1 lean_rate(op_rows[])op_loops[]200 tab_names[(strlit "htab_grow",([top],0))].




Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).


Local Opaque YlsP.


End Price.
End Qdv2.

Module Qdv3.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
 
Import Q5E QduQ QduR QduS.

Import QduW Qdv2 QJ6 Qfp.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).




End Loops.
End Qdv3.

Module Qdv4.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Section Deep.
 
Variables(mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some(price p)else if has_loop p then match p with
|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b))
|If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus(Some(YI p)) (deep_quote b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YkgT prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b))
|_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YUU:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis prices_ok:YiY root start prices.
Hypothesis rate_ok:Yeh C root start rate.
Hypothesis Yl2q:forall p,mark p=true ->Yb7 C root start p(price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->Yb7 C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as<-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as<-;reflexivity);exact(Yl2q p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start YUU prices_ok rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply YiR in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgR C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgS C _ _ _ _ _ _ _ _ _(Y2v C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QLC.YkiX C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Deep.
End Qdv4.

Module Qdv5.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbl QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 QaB QaV QJQ Qn1 Qc1 Qa7 QaN Qdi Qam QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
Import finite_map alist.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qlz Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdOG QdM3 Q7B QOA Qio Qa5 Qad Qdj QaH Qdz QsT Qfi QdOH QBx Q9D QdOI Qgk QeS.
Import Basic Ast HostMemory.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 QdLt Q9D QOA QXQ QaG QaH Qae QdOP QaS QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI Qee QdWP QdOQ Qfp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152/\
room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(Yhw c sys)(Yhw c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yo sys h ->w2n h<=w2n tx) ->YbY b tx ->
Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAU _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yan b tx 16(Yx r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(YksN b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yx r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,Ysq,Yo in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yz)eqn:Hi;
lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yk0Y start lower ->
forall sys inc(b:S),reached QG.entry_call start Yal sys ->reached Yal sys Ybo inc ->
reached Ybo inc YbN b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YRO start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YjQN out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected
(YjQM out sys inc b bs pl rows n bo arr Frame Work))
as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&
_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yal sys ->reached Yal sys Ybo inc ->
reached Ybo inc YbN b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 1 _ Yc3)(Yqv 1 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+1)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YkZN input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(Yhw 1 sys)(Yhw 1 inc)(Yhw 1 b)
(Yos 1 _ _ _ _ Root) (Yos 1 _ _ _ _ Route) (Yos 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End Qdv5.

Module Qdv6.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QdOO QdOP QdOQ QdOR QdWQ QJ0 Qgk QdWz Qdbt QdeH QdeI QdeN QdeM QXQ QduP Qdv5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition counted_price m tail:N:=YI YpV+(YI Ye89+(YI YVw+(YI Ye87+
(1+((YI account_loop+(YI account_loop+account_row_price)*m)+tail))))).
Local Opaque YdC Yb3 source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 16 acc ->Yan s acc 24 m ->
(forall z,reached YpV s Yb3 z ->mapped z ->has_heap z ->Yfx C z Yb3 tail) ->
Yfx C s YpV(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YpV s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI YpV)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Ye89))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold Ye89 in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YktN y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YI YVw)with(YI(Dec(strlit "cap")One(Ye7z(strlit "aw"))Ye87))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YOJ z _ acc m c Az Cz Vc)as ->.
rewrite YktM in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Yks8 C u _ _ _(count_rounds C YpV s u(strlit "i")(strlit "cap")YdC account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(YzW C _ _ _ _ YktL(Yfi _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Yb3)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition YlsQ:N:=Eval vm_compute in counted_price 0 scan_base.
Definition YlsR:N:=Eval vm_compute in scan_byte+(YI account_loop+account_row_price)/120+1.
Eval vm_compute in(YlsQ,YlsR,scan_byte).


Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.


 


End Facts.
End Qdv6.

Module Qdv7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdOM Qgk Qfp.
Import Lia.
Import QdX5 Qab QeS Qld QaS Qae.

Theorem YlsS {F} (s z t:state 64 F)r:
mapped s ->reached Yal s YpV z ->evaluate(Yal,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YpV=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,Ysq;change(w2n Yz)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yal s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 YlE8)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YC7 tail_mark Yxf(proj1 tail_scope)a x b y(YP _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(YlE9 _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].

destruct(YhK _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End Qdv7.

Module Qdv8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdOM Qgk Qfp.
Import Lia.

Import QdX5 QBx Qdv7.
Lemma YlsT {F} rate price byte(s:state 64 F):
mapped s ->has_heap s ->floor_ok Yal=true ->
(forall d,(forall z,reached Yal(Yhw 1 s)Yb3 z ->room s<=room z+d) ->
(forall z,reached Yal(Yhw 1 s)YpV z ->room s<=room z+d) ->
Yfx rate s Yal(price+byte*d)) ->
Yfx(rate+byte)s Yal price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YhK _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yal(Yhw 1 s)Yb3 z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlEA(Yhw 1 s)z(Yhw 1 t)r M R(YkOE 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached Yal(Yhw 1 s)YpV z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlsS(Yhw 1 s)z(Yhw 1 t)r M R(YkOE 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End Qdv8.

Module Qdv9.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QdOO QdOP QdOQ QdOR QdWQ QJ0 Qgk QdWz Qdbt QdeH QdeI QdeN QdeM QXQ QduP Qdv5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qdv6.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.


 


End Facts.
End Qdv9.

Module QdvA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qc2 Qcn Qqs Qqf Qmx Qi6 Qja Qcf QvD QAk QuO Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QH1 QFx QE6 QdLt Q9D QF7 QaE Qat Qag Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I Qch Qao Qbl QcH Qdq Qb0 Qrm Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QRF Qb1 Qar Qez Qbo Qaw Q22 Qc5 QJQ Qdi QbH QmA Qky QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qc6 Qdp Qjn QZ QZl Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qol QT QU Qcc Qan Qvb QmK Qre Qai Qc1 Qwh QeW QdS QjY Qad Qay QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P QL4 QhV QI5 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI QdeB QdeC QdeG Qy4 Qy6.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdWP Qgk QsZ QdOJ.

Import QdWz Qdbt QdeH QdeI.
Import words alignment.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE Q8K QT QtG.
Import option.
Import Qak QN QT Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh QNI Qq1 Qgk Qfp QLC Qc7 QBr QdON QnM QY4 QXP QWD.

Import QyV QsZ QdWy QL7 QJ0 Qdbt QdWz QdOK QdOL QkL QmM QdM5 Qfp Qvx Qae QbJ QXP QWD Qy7 QYl.
Import List.
Import QcV QdeB QdeC QdeJ Qdbz Qdby QdeK QdeL Qdbu QdeH Qdbt QdeM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import QdeO QdeS.
Local Opaque Yuj sharp_rows Yg4 paid_quote YaX YwI full_rate Yksf changed squote cquote Yi5.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yal sys ->reached Yal sys Yb3 z ->
settled Yb3 z witness_rate lean_extra Yi5 lean_price).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(YlSe Yc3 YfK)(YaA _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YbV QG.entry_call(set_clock k s0)YYL).
{ intros ps p sh E;change(fst YYL)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qoq.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YlKx Yb3 z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi5 _ Q).
- intros p n Qp;exact(YlA _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YlA _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YFc ->floor_ok q=true ->(forall y,reached Yb3 z q y ->calm y q b) ->settled Yb3 z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlSj q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled Yb3 z q n b In Qq(YlA _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YFc)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YFc)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Y6M _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YFc)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
 
Definition low_scan_byte:N:=Eval vm_compute in(YI outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YI outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlSV(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlSV 0 0).
rewrite N.mul_assoc;unfold YlSV;rewrite N.mul_0_r.
revert H;generalize((YI outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YksP z ->outer_delta sys z ->
room sys<=room z+d ->
Yb7 C Yb3 z Yi5 economical_price ->
normal_paid C Yb3 z Yi5 lean_price ->
Yfx C z Yb3(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All)
(tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(Yks8 C z _ _ _(YlSZ C z(economical_price+row_cost lean_price 1747626)tx out m M H(YlSY C economical_price Yb3 z lean_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QdvA.

Module QdvB.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QdOO QdOP QdOQ QdOR QdWQ QJ0 Qgk QdWz Qdbt QdeH QdeI QdeN QdeM QXQ QduP Qdv5 Qdv6 QdeS QdvA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Opaque YdC Yb3 source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in QdvA.low_scan_byte+(YI account_loop+account_row_price)/120+1.
Eval vm_compute in(low_builder,low_both,QdvA.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+QdvA.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YI account_loop+account_row_price<=(low_both-QdvA.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:QdvA.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YI account_loop+account_row_price)low_both QdvA.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys YpV z ->room sys<=room z+d) ->
(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 lean_builder_rate Yal sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(transaction_taken Yc3 YfK)
(YaA _ _(YktV Yc3 YfK)(YaA _ _(transaction_delta Yc3 YfK) (YaA _ _ economical_rate(covered_low_row Yc3 YfK))))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yal sys YpV s)in At;change(Yfx lean_builder_rate s YpV(low_builder+low_both*d)).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YktS sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yl b))in Took;rewrite<-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yl b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yl b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Yks8 lean_builder_rate s YpV _ _(builder_counted lean_builder_rate s(scan_base+QdvA.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YME witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YlA _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys YpV z ->room sys<=room z+d) ->
(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 rate Yal sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(YbZ _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YME lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End QdvB.

Module QdvC.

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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 QUS Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QdNX QduW QduZ.
Import ListNotations. Open Scope N_scope.

Import Qduq.
Lemma YlsU C(start:state 64 HostMemory.HostMemory):
Y9N QG.entry_call start Qduq.tx_loops ->
Yb7 C QG.entry_call start QdLm.warm_loop Qduq.warm_price.
Proof.
intros L. refine(YzW C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold Y9N in L. rewrite List.Forall_forall in L.
apply(L(warm_mark,Qduq.warm_price)).
- unfold Qduq.tx_loops. do 5 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma YlsV C(start:state 64 HostMemory.HostMemory):
Y9N QG.entry_call start Qduq.tx_loops ->
Yb7 C QG.entry_call start QdLm.YkYa Qduq.slots_price.
Proof.
intros L. refine(YzW C _ _ _ _ _ _);[vm_compute;reflexivity|].
unfold Y9N in L. rewrite List.Forall_forall in L.
apply(L(YkYU,Qduq.slots_price)).
- unfold Qduq.tx_loops. do 6 right. left;reflexivity.
- vm_compute;reflexivity.
Qed.
End QdvC.

Module QdvD.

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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QJ6.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import QWj.



Import QAG QXH.


Local Opaque grow Yl9 Ydo known YiW.
Import Q4I QdXN QdeA.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].


Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=YiW lean_rate(known(Ydo extras)sharp_rows)Yg4 200 base_names[(strlit "htab_set",([top;top;top],QdYH.YlG9));(strlit "get_code",([top;top],QdeT.YlSr));(strlit "ws_get_account_optional",([top],66322741437990))].
Definition base_walk:=walk lean_rate(known(Ydo extras)sharp_rows)Yg4 base_rates 200[].
 
Definition tail_price:N:=352901442155703.
Definition account_price:N:=133171184178810.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=186773042393512.
Definition code_row:N:=Eval vm_compute in QdeU.YlSv+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in QdeU.YlSw+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(Ydo extras)sharp_rows)Yg4 auth_rates 200[].
Import Qfp Qq1 QBZ QdWt Qyj Qde7 QdXO Qdc2 Qde6 QNI Qrp QdeV.
Definition auth_byte:N:=32000000000000.
Definition signer_flat:N:=Eval vm_compute in match low_rate auth_walk auth_byte YlSB with Some n=>n|None=>0 end.
Local Opaque low_rate.
Print signer_flat.
Lemma marked_checked:YfN(low_rate auth_walk auth_byte YlSB)signer_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma tail_checked:base_walk QdeU.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QdeU.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QY4.YHW YlSB QdeU.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaX YlSB(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
Theorem signer_delegation:YklJ ->
covered_starts(fun _ _ s0 k=>Yb7 auth_byte QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)signer_flat).
Proof.
pose proof marked_checked as Q;intro O;refine(YbZ _ _ _(YaA _ _ O YlE5));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YbV(Yh guestFn_set_delegation)s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(YbV(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(Yg2 _ _ "calculate_blob_gas_price" _ _ _(Yfi _ _ _ _(QdbT.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:YiY(Yh guestFn_set_delegation)s(YaX YlSB)).
{ refine(Qrp.put_given _ _ _(strlit "recover_authority",YlLX) (YkeN _ _ _(YLV(Yh guestFn_set_delegation)s YoL Gm))_).
refine(Yg2 _ _ "recover_authority" _ _ _(Yfi _ _ _ _(YlSA _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(YdY lean_rate(Yh guestFn_set_delegation)s)base_rates).
{ unfold base_rates;apply Ysb;[exact(Ylj _ _ _ Ge)|apply YmB|].
constructor.
- intros ps body sh D sx vs Re M H _ _ _.
assert(E:body=Yh guestFn_htab_set)by exact(f_equal body_of(eq_trans(eq_sym D)QdYI.set_declared)). subst body.
exact(YzW lean_rate _ _(Yh guestFn_htab_set)_ ltac:(vm_compute;reflexivity)(Yfi _ _ _ _(QdYH.YlGA _))sx Re M H).
- constructor;[|constructor;[exact(ws_entry _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(YzW lean_rate _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Yfi _ _ _ _ QdeT.YlSs)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Yb7 lean_rate(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(Qpb.walk_ok lean_rate _ Yg4 _ _ _(Ylj _ _ _ Ge) (YmB _ _)Rb 200%nat p[]n z W Re M H(QkL.knows_none _ z)). }
assert(Rs:List.Forall(YdY lean_rate(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(QdeU.YlSy lean_rate _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(QdeU.YlSz lean_rate _ _ account_price _ _ _(QY4.Ykis _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
refine(low_rate_ok auth_walk(Yh guestFn_set_delegation)s auth_byte YlSB _ _ _(Ygh _ _ Q)s(reached_root _ _)).
- exact Env.
- intros p n W z Re M H;unfold auth_walk in W;exact(Qpb.walk_ok lean_rate _ Yg4 _ _ _(Ylj _ _ _ Ge) (YmB _ _)Rs 200%nat p[]n z W Re M H(QkL.knows_none _ z)).
Qed.
End QdvD.

Module QdvE.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Qa7d.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi Q2N Qa7d QddJ Q6s Q71 QY QmJ Qa7i Q8K.

Import QddK QNy.

Import QddM Qa7d Q6s Qa7Y.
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
Import QG QJ QQ Qn1 QN QT Qab Qaa Qaj Qau QU Q26 Qam Qu2 Q33 Q7q QRY Qch Q7d Qbr QNy QaN Q28 QB4 Qka QSr QaM Qai Qae Qad Q4V Qaw Qag QdJ Qan Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfe "sender").
Local Abbreviation price:= (Yfe "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QddL QmJ Q2N QY Qa7i Q6s.
Local Abbreviation charge:=(Yfe "intrinsic").
Local Opaque evaluate Yi.
 
Definition YlsW:N:=2144.
Theorem YlsX {F} (s t:state 64 F)tx ret p count widths auth:
Ya s(strlit "tx")tx ->mapped s ->evaluate(Yand,s)=(Some(panSem.Return ret),t) ->
Yj s tx 0=panSem.Word(n2w 4) ->Yj s tx 280=panSem.Word auth ->w2n auth<=Yjo 16 ->
Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
(forall off,In off[0;280] ->memaddrs s(tx+n2w off)%w) ->w2n auth<=YlsW.
Proof.
intros Tx M Run Tag Auth Bound Base Num Len Keys Stored Dom.
assert(Rd:forall off w,In off[0;280] ->Yj s tx off=panSem.Word w ->eval s(Qa7Y.YvX off)=Some(ValWord w)).
{ intros off w I C;exact(Qdh.YKW s _ _ w(Ybd s _ tx(n2w off)Tx)(Dom off I)C). }
destruct(YbAt s t ret auth M Run(Rd 0 _ ltac:(cbn;auto)Tag)(Rd 280 _ ltac:(cbn;auto)Auth))as(ch&u&_&_&ws&Receipt&_&gas&_&Cap).
pose proof(YbAS _ _ Receipt)as Rows.
assert(Same:widths=ws).
{ destruct Receipt as[(_&Zero)|(q&m&Q&NumM&Cells)].
- pose proof(YbCa _ _ _ _ Tx Zero)as Z;rewrite Tag in Z;discriminate Z.
- pose proof(YbCa _ _ _ _ Tx Q)as Bq;pose proof(YbCa _ _ _ _ Tx NumM)as Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
eapply YbBt;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws;rewrite fixed_terms_value,YbAH in Cap;unfold YlsW.
change(Yjo 16)with 1944059872 in Bound;change(Yjo 24)with 1296039915 in Rows;change(dimword 64)with 18446744073709551616 in Cap.
specialize(Cap ltac:(lia));pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.

Definition YlsY {F}(s:state 64 F)tx:=
Yj s tx 0=panSem.Word(n2w 4) ->
forall p n widths auth,Yj s tx 280=panSem.Word auth ->w2n auth<=Yjo 16 ->
Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->
list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->w2n auth<=YlsW.
Theorem YlsZ {F} mark target(u s:state 64 F)tx:
mapped s ->Ya s(strlit "tx")tx ->
mark YaeM=false ->caller_path mark target u YaeM s ->
(forall off,In off[0;280] ->memaddrs s(tx+n2w off)%w) ->YlsY s tx.
Proof.
intros M Tx No Path Dom Tag p count widths auth Auth Bound Base Num Len Keys Stored.
unfold YaeM in No,Path.
destruct(YO7 _ _ _ _ _ _ _ _ _ No Path)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some
([(tx_key,One);(YZ5,One)],(Yand,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
pose proof(Yb9c s _ _ _ _ _ _ _ Args D(proj1 M)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
exact(YlsX child z tx v p count widths auth Local M Calc Tag Auth Bound Base Num Len Keys Stored Dom).
Qed.
Theorem Ylsa {F}(start m p:state 64 F)tx:
mapped start ->reached QG.entry_call start(Yde false)m ->
caller_path price YfP p(Yde false)m ->
Ya p(strlit "tx")tx ->(forall off,In off[0;280] ->memaddrs p(tx+n2w off)%w) ->YlsY p tx.
Proof.
intros M R Path Name Dom Tag a n widths auth Auth Bound Base Count Len Keys Stored.
destruct YlRM as(First&Slots&Read).
destruct(Ywy charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
pose proof(path_mapped _ _ _ _ Ms(cut_path_reaches _ _ _ _ _ Tail))as Mp.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yxv _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfH _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact Yadx).
pose proof(Yf5 _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Yj in Tag,Auth,Base,Count;rewrite Mem in Tag,Auth,Base,Count,Stored.
refine(YlsZ price YfP p s tx Ms Tx eq_refl Tail _ Tag a n widths auth Auth Bound Base Count Len Keys Stored).
intros off I;rewrite(proj2 Ms),<-(proj2 Mp);exact(Dom off I).
Qed.
End QdvE.

Module QdvF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Import SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import QaP QTv QZ QX9 QbW Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QX9 QbW Qat QaE Q8K QT QtG.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4h Qdk QQ Qat QaE QcV QbS Qc2 QbW QaX QmG Qaa QJ Qbr QeX QaB Qc5 Qa7 Qam Qbi Qc7 Qa5l Qa5m QdMJ QaN QcX QU Qvx Qit Qhm QTv QdY QtG QAQ QdMK QhI QkL QK9 Qpw QmM QxR Qyc QdM5 QwV QtV QxY QZ3 Qrp QsL QeM QeO Qlh.
Import list.
Import finite_map.
Import SourceSemantics.
Import QNI Qq1 Qgk Qfp QLC.
Open Scope N_scope.
Import QdY Q1B QY4 QdXL QdXM.
Local Opaque evaluate source_work.
Import QdXN QdeV.

 
Local Opaque YEC Yi Yuj sharp_rows Yg4 paid_quote.
Section Counted.
Context {F:Type}.
Variable C:N.
Lemma Ylsb root(start:state 64 F)price cap(s:state 64 F)count:Yb7 C root start YEC price ->
reached root start YP1 s ->mapped s ->has_heap s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")count ->w2n count<=cap ->
Yfx C s YP1(YI YP1+(YI YP1+price)*cap).
Proof.
intros Price Re M H I Count Cap.
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
set(d:=Ye5 count-Ye5(n2w 0)).
assert(P:Yfx C s(While g YEC)(YI(While g YEC)+(YI(While g YEC)+price)*d)).
{ refine(paid_rounds C root start g YEC
(fun st j=>Ya st(strlit "n")count/\exists i,Ya st(strlit "i")i/\j=Ye5 count-Ye5 i)price Price _ d s Re M H _).
2:{ split;[exact Count|exists(n2w 0);auto]. }
intros st n v res u _ Map(Nn&i&Id& ->)G NZ Cl Run Ok.
pose proof(ProofBatch0020.Qa5l.signed_auth_guard _ _ _ _ Id Nn G NZ)as Small.
pose proof(YhS(strlit "i")YEC 1 eq_refl(dec_clock st)i Id)as D;rewrite Run in D.
pose proof(YhS(strlit "n")YEC 0 eq_refl(dec_clock st)count Nn)as Save;rewrite Run,(proj1 WORD_ADD_0)in Save.
assert(Upper:Ye5 count<dimword 64)by(apply N.mod_lt;discriminate).
pose proof(YQ7 i 1(Ye5 count)Small ltac:(lia))as Next.
destruct res as[rr|];[destruct rr|];try solve[lia|contradiction];
(exists(Ye5 count-Ye5(i+n2w 1)%w);split;[lia|split;[exact Save|eexists;split;[exact D|reflexivity]]]). }
assert(Le:d<=cap).
{ eapply N.le_trans;[|exact Cap];unfold d;change(Ye5(n2w 0))with 9223372036854775808;unfold Ye5.
pose proof(N.Div0.mod_le(w2n count+INT_MIN 64)(dimword 64));change(INT_MIN 64)with 9223372036854775808 in*;lia. }
change(Yfx C s(While g YEC)(YI(While g YEC)+(YI(While g YEC)+price)*cap)).
intros r t k E Nt W;destruct(P r t k E Nt W)as[X Y];split;[|exact Y].
eapply N.le_trans;[exact X|apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,Le].
Qed.
Definition Ylsc item cap:=5+(2+(1+((4+(4+item)*cap)+2))).
Theorem Ylsd root(start:state 64 F)price cap:Yb7 C root start YEC price ->
(forall s w,reached root start Yke7 s ->eval s Yke5=Some(ValWord w) ->w2n w<=cap) ->
Yb7 C root start Yke7(Ylsc price cap).
Proof.
intros Price Cap s Re M H.
refine(Qpb.at_dec C s(strlit "n")One Yke5 _ _ M H _);intros v Rd Sh.
destruct(QcX.Yg0 _ _ _ Rd)as(w& ->).
set(s1:=set_var(strlit "n")(ValWord w)s).
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ Rd Sh))as R1.
refine(Qpb.at_dec C s1(strlit "i")One(Const(n2w 0))_ _ M H _);intros v E0 Sh0;injection E0 as<-.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run(strlit "i")One(Const(n2w 0))Yke6 s1(ValWord(n2w 0))eq_refl Sh0))as R2.
set(s2:=set_var(strlit "i")(ValWord(n2w 0))s1)in*.
refine(Qpb.at_seq C s2 YP1 _ _ _ _ _).
- refine(Ylsb root start price cap s2 w Price(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M H _ _(Cap s w Re Rd));
unfold s2,s1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros u _ Hu r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn in E,W.
injection E as<- <-;injection W as<-;split;[cbn;lia|intros _;exact Hu].
Qed.
End Counted.
Definition cap_mark(n:N)(p:prog 64):option N:=if YaeN "n" p then Some n else None.
Example cap_regions n:marked_regions(cap_mark n)Yke4=[(Yke7,n)].
Proof. reflexivity. Qed.
Section Quote.
Variable quote:prog 64 ->option N.
Definition Ylse C m cap:option N:=match cheap_item quote C m with None=>None|Some n=>
paid_quote C(YHW m)(YaX m)(Ykiq C m)(cap_mark(Ylsc n cap))60 Yke4 end.
Local Opaque Yke4.
Theorem Ylsf {F} root(start:state 64 F)C m cap n:YiY root start(YaX m) ->
(forall p k,quote p=Some k ->Yb7 C root start p k) ->
(forall s w,reached root start Yke7 s ->eval s Yke5=Some(ValWord w) ->w2n w<=cap) ->
Ylse C m cap=Some n ->Yb7 C root start(Yh guestFn_set_delegation)n.
Proof.
intros Env Parts Cap Q;unfold Ylse in Q;destruct(cheap_item quote C m)as[k|]eqn:I;[|discriminate Q].
pose proof(cheap_item_ok quote root start C m Env Parts k I)as Item.
assert(N1:forall q j,List.In(q,j)(marked_regions(cap_mark(Ylsc k cap))Yke4) ->Yb7 C root start q j).
{ intros q j In;rewrite cap_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Ylsd C root start k cap Item Cap). }
exact(paid_quote_ok C(YHW m)(YaX m)(Ykiq C m)(cap_mark(Ylsc k cap))root start(Ykis root start m Env)Env(Ykiw root start C m Env)60%nat Yke4 n N1 Q).
Qed.
End Quote.
End QdvF.

Module QdvG.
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
Import QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao Ql3 QcY QbN Qaj Qau Qaf Qaa Qag Qbv QaM Qn1 QFf Qan Qcb Qj2 QEH Qb1y Qb27 Qb26 Qjd Qb2E Qb1w Qad Qaq Qb2G Q3S Qb0e Qka QiK Qbh Qa7 Qb0t QB4 QNy QaN Qbr Qbf Qb1x Qav Qai Qb2H Qlz QyI QNK Qb2I Qb2e Qvp Qah Qcc QE5 Qb2s QQS Qb2r Qmb QY QZ.
Import Parameters.
Import QcER QdvE.
 
Definition Ylsg {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart/\w2n te+200<=w2n msg/\
Yj s msg 8=Word te/\(exists h,Yo s h/\w2n msg+176<=w2n h/\w2n YG<=w2n te) /\exists n,Yj s te 152=Word n/\w2n n<=YlsW.
Definition Ylsh {F}(e:state 64 F)lower:=
forall a,caller_path Ylc Yjz a Yd9 e ->lower<=clock a ->
exists te,Yo e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\
(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\exists c,Yj a te 152=Word c/\w2n c<=YlsW.
Theorem Ylsi {F}(e site:state 64 F)msg first fence:
Yo e fence ->YLW site msg fence first ->
warming_origin e site msg ->
Ylsh e(clock site) ->
(forall a u,caller_path Ylc Yjz a Yd9 e ->Yo a msg ->
(forall h,Yo e h ->w2n h<=w2n msg) ->reached Yjz a YOd u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->
YelD u(clock site)(fence+n2w 152)%w) ->
Ylsg site msg fence.
Proof.
intros Hp(top&warm&Hw&_&High&_&Fit&End&_)
(a&Path&Visit&M&Ha&Limit&Order&Header&Older&_)Count Read.
destruct(Count a Path(YaE _ _ _ _ Visit))
as(te&Hte&Floor&Named&Below&cnt&Z&Size).
unfold Yo in Hte,Hp;rewrite Hp in Hte;injection Hte as<-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8(Word fence)ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(Yeo4 a sn s1 msg tab M Ha Limit At Edge Htab)fence Named).
- split;[exists top;split;[exact Hw|split;[lia|exact Floor]]|];exists cnt;split;[|exact Size];unfold Yj in*;apply eq_trans with(memory a(fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite Yq|rewrite Yq|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];
change(dimword 64)with 18446744073709551616 in*;change scratchStart with 2952790016 in*;lia.
Qed.
Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qcc Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcEq QiE.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcEr QdvE.
Theorem Ylsj input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
forall pre m site,reached QG.entry_call start Yal pre ->inv pre ->
Yj pre bo 24=Yj first bo 24/\YoV pre bs bo arr ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
caller_path Ym0 YcS site(Yde false)m ->
lower<=clock site ->
inv m ->YeaP bo arr pl rows n bs cells m ->
(forall e,caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
YSZ e/\Ylsh e lower) ->
exists msg te,Ya site(strlit "m")msg/\Ylsg site msg te.
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YC0 input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yqe input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables Quota.
assert(Mid:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekQ start pre m lower bs pl rows n bo arr c M(Yae _ _ _ D)U P
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yo e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->caller_path Ylc Yjz a Yd9 e ->Yo a mv ->
(forall h,Yo e h ->w2n h<=w2n mv) ->reached Yjz a YOd u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,Ya u(strlit "sender")key/\forall protect,Yem6 u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhmP input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yena start e a u bs pl rows n bo arr tx log buf key mv _ M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YenL u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbT site msg 152/\YbT site msg 160) /\inv site/\((forall e,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->YoV e bs bo arr) ->YoV site bs bo arr) /\
exists e,caller_path YeB Yd9 e(Yde false)m/\lower<=clock e/\
inv e/\YeoF e site/\YeoE e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(_&_&_&e&ToE&TimeE&_&Data&AtMessage&_).
destruct(Quota e ToE TimeE)as(RecipientSeed&Count);pose proof Data as((fence&h&Fence&Limit) &_).
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhmR&Named&WarmTables&_&Origin).
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
exists msg,fence;split;[exact Named|].
apply(Ylsi e site msg YhmR fence Fence WarmTables Origin).
- intros a PathA TimeA;apply(Count a PathA);lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(YemD u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
assert(InvE:forall e,caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhmO input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbT site msg 152/\YbT site msg 160) /\inv site/\ ((forall e,caller_path YeB Yd9 e(Yde false)m ->
lower<=clock e ->YoV e bs bo arr) ->YoV site bs bo arr) /\
exists e,caller_path YeB Yd9 e(Yde false)m/\ lower<=clock e/\
YeoF e site/\YeoE e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yae _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhlj e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(YeoD start e a sn s1 mv tab M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QdvG.

Module QdvH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qbv Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaa Qbv QaM QvI Qud QHa QE5 QcW Qjd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qau QA4 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QZ QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbPh Qe3 Qdk QaM QaF Qce Qqv QPK QbPj QA4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbPi Qb0Y QaNZ QaKi QaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPg QCW QbNq QzG QaR QbE QaL Qah QiU Qai QdQ Qmb QY Qfa QJ Qaf QG Qag QQ QN QT Qab Qfc QbD Qad QaG Qae Qaj QU Qb0T Qbv Qau QmI QZ QaY Qa7 Qpx QJ7 Qi1 QuJ QrA Qfk Qav Qdi Qdn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaa Qbv QaM QvI Qud QHa QE5 QcW Qjd QbPn QwM QbPj QbPh QbPk QdvE QdvG.
 
Import alignment.
Import Qap QaF Qe3.
Definition heap_ready {F}(s:state 64 F):=exists hp,Yo s hp/\sourceBase<=w2n hp/\w2n hp<=w2n Yz/\aligned 3 hp.
Theorem Ylsk {F}(start sc e w o:state 64 F)msg te lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YcS sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->
Ylsg sc msg te ->
reached YcS sc Yhm e ->Yy e=Yy sc ->
follows_route YYr Yhm e(YqY(strlit "process_message"))w ->Yy o=Yy w ->
Ylsg o msg te.
Proof.
intros M B U P Rc Time Mc(Sized&Gap&Link& (top&H&Cap&Tl) &cnt&Cell&Size)Entry G0 Route Out.
assert(Reg:Ypq sc msg).
{ apply(Ybdl start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLH start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(YZP sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yo in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc Entry)).
change(follows_route(YoZ++[seq_first;conditional_no])Yhm e(YqY(strlit "process_message"))w)in Route.
destruct(YGz _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YUP e mid r C Pre)as(_& ->).
pose proof(Yeeu _ _ _ Tail)as ->.
destruct(YLG e mid YdI top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
split;[exact Sized|split;[exact Gap|]];split;[unfold Yj;rewrite Mo,Keep,Me;[exact Link|rewrite Yq by(pose proof(w2n_lt top);lia);lia]|].
split;[exists(Yab top(n2w 96));split;[unfold Yo;rewrite Go;exact(proj1 New)|split;[lia|exact Tl]]|].
exists cnt;split;[|exact Size];unfold Yj;rewrite Mo,Keep,Me;[exact Cell|rewrite Yq by(pose proof(w2n_lt top);lia);lia].
Qed.
Theorem Ylsl input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg te:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open o ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->Yy depth=Yy t ->Ya o(strlit "msg")msg ->
Ylsg o msg te ->Yj depth child 112=Word msg/\Ylsg depth msg te/\heap_ready depth.
Proof.
intros D start U P Ro Enter Run Time Same Arg(Sized&Gap&Link& (hp&H&Cap1&Tl) &cnt&Cell&Size).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start Yfs en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YWn en t _ Run)as Step.
destruct(Y3l start en(lower+1)Map(Yae _ _ _ D)U P V ltac:(lia))
as(h&fp&sp& (Ptr&_) &Lo0&Hi0&_&_&_&Al0&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
assert(Range:sourceBase<=w2n hp/\w2n hp<=w2n Yz/\aligned 3 hp)by exact(conj Lo0(conj Hi0 Al0)).
destruct(YXI input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg Sized)as(Field&Keep).
assert(C:code o=Yi)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yap _ _ opening_heap_table(Yfs,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yj;rewrite M;exact Field|].
split;[|exists hp;split;[unfold Yo;rewrite G,Heap;exact H|exact Range]].
split;[exact Sized|split;[exact Gap|]];split;[unfold Yj;rewrite M,Keep;[exact Link|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exists hp;split;[unfold Yo;rewrite G,Heap;exact H|split;[exact Cap1|exact Tl]]|].
exists cnt;split;[|exact Size];unfold Yj;rewrite M,Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Definition Ylsm {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->
exists msg te,Ya sc(strlit "m")msg/\Ylsg sc msg te.
Definition Ylsn {F}(start:state 64 F)lower:=forall w msg,reached QG.entry_call start Ye1 w ->lower<=clock w ->
Ya w(strlit "msg")msg ->exists te,YgX w msg te.
Theorem Ylso input ctxt s0 k o msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ylsm start lower ->Ylsn start lower ->
reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->
exists te,YgX o msg te \/Ylsg o msg te.
Proof.
intros D start U P Invoked Created Ro Time Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yg5H input ctxt s0 k o msg lower D U P Ro Time Name)as[(te&Empty)|(en&w&Path&Same& [Creation|Call])];[exists te;now left| |];
pose proof(YaE _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(YaE _ _ _ _ Pw).
destruct(Created w msg Rw ltac:(lia)Mw)as(te&Empty).
exists te;left;unfold YgX,Yj;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(YaE _ _ _ _ Pw);pose proof(YMo _ _ _ _ _ Route);pose proof(YaE _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Invoked sc Rc T)as(m&te&Mm&Q);unfold Ya in Mc,Mm;rewrite Mc in Mm;injection Mm as<-.
exists te;right;exact(Ylsk start sc e w o msg te lower M(Yae _ _ _ D)U P Rc T Mc Q Entry G Route Same).
Qed.
Theorem Ylsp input ctxt s0 k depth lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ylsm start(lower+1) ->Ylsn start(lower+1) ->
reached QG.entry_call start YaY depth ->lower<=clock depth ->
exists ev msg te,YF depth ev/\YH ev/\Yj depth ev 112=Word msg/\(YgX depth msg te \/Ylsg depth msg te/\heap_ready depth).
Proof.
intros D start U P Invoked Created At Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg5D start depth C At)as(prep&o&ls&rt&child&t&m&Prep&Path&Same&Ro&Enter&Run& -> &Named&Route).
assert(T:lower<=clock t)by(pose proof(YaE _ _ _ _ Path)as L;change(clock depth<=clock t)in L;lia).
change(Yy depth=Yy t)in Same.
destruct(Y1p input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Fr&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
assert(Active:YF depth child)by(unfold YF;rewrite G;exact Ev).
pose proof(YWn _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
destruct(Ylso input ctxt s0 k o m(lower+1)D U P Invoked Created Ro To Named)as(te& [Empty|Quota]);exists child,m,te;(split;[exact Active|split;[exact Fr|]]).
- destruct(Yd3U input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m te Named Empty)as(Link&Rest).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
split;[unfold Yj in*;rewrite M;exact Link|left;unfold YgX,Yj in*;rewrite M;exact Rest].
- destruct(Ylsl input ctxt s0 k o ls rt t child depth lower m te D U P Ro Enter Run T Same Named Quota)as(Link&Q).
split;[exact Link|now right].
Qed.
End QdvH.

Module QdvI.
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.
Import QgH QPS Q9M QTN QZh QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcyr Qcys QcGQ QgH Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QuR Qd1u QYW Qpx QuJ Qdn Qfk QcI Qbv QmI QcM Qbz Qd2W QczP Qczo QcyO QczX QfT Qoi QmF QdV Qj5 Qas Qbh Qd2X QaN Qmb QCW Qt5 Qfa Qcze Qd2V Qd2E QPS Qd2a.
Local Opaque evaluate Yi guestAst.
Import Qd4I Qd4J QuT QuR Qcf Qd4K.
 
Theorem Ylsq input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->
Yhu start(lower+1) ->forall w msg,
reached QG.entry_call start Ye1 w ->lower<=clock w ->Ya w(strlit "msg")msg ->exists te,YgX w msg te.
Proof.
intros D start U0 P0 Systems Txs Rest w msg Rw TimeW Mw.
destruct(Ycu _ _ _ U0 P0)as(U&P).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YjNH start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&
In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(YjU8 c w(path_mapped _ _ _ _ M Rc)Path)as Early.
assert(ToC:reached site sc QcI.creation_body c).
{ exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Steps)
(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Pick)DC))). }
pose proof(YaE _ _ _ _ ToC)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (Yn _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YQx input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YOp input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD9 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNN input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P
(fun m0 Hm=>YXJ input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm)
(YjKa input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))
Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)
as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
assert(Origin:QuR.wrapper_packet_origin start lower QcI.creation_body c msg packet).
{ destruct Src as(site0&ls0&ret0&Re&Ent&Eq&Time&Rem).
exists site0,ls0,ret0;refine(conj Re(conj Ent(conj Eq(conj _ Rem))));lia. }
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
exists fence.
exact(YjU9 input ctxt s0 k lower c w bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U0 P0 Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Origin Rc Room Mc Seed Ln Path TimeW Reg).
Qed.
End QdvI.

Module QdvJ.
Import Qad QbIt QaWG QbIp QbIs Qbf Qdi.
Import alignment.
Import QuJ Qbx QaY.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QbIn QbIr QbId Qwl.
Local Example read_path:prefix_target Y1L[strlit "tx";strlit "lst"]YL1=
Some(Seq Y6U(Seq YflX YflY)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y1L YL1)=true/\
call_global_check heap_key(enabled YbCx)(before_mark Y1L YL1)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match YL1 with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq Y6U(Seq YflX YflY).
Local Example arr_path:unique_route(spine_route Y1L after_arr)Y1L after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:
code s=Yi ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
caller_path Y1L at_recipient t YL1 s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y4E _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y1L after_arr)YL1 s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaS. }
unfold Ya;rewrite(Yl6 _ _ _ _(strlit "arr")u t arr_path eq_refl(Yfb _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:
FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
Ya s(strlit "nfields")fields ->caller_path Y1L at_recipient t YL1 s ->count=fields.
Proof.
intros L N P;pose proof(Y4E _ _ _ _ _ P)as Path.
destruct Path as(q&u& [= <-] &Edge&q' &v& [= <-] &Check&Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn[set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields))then n2w 1 else n2w 0)= (n2w 0:word 64)))then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F)name body pc params sh(p rem:word 64):
FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->
lookup_code Yi name[ValWord p;ValWord rem]=Some(pc,(params,sh)) ->
Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:
mapped en ->YaL en h f sp ->YbI h f sp ->w2n p+w2n rem<=w2n h ->
args=[ValWord p;ValWord rem] ->
lookup_code Yi YbAz args=Some(Yh guestFn_rlp_list_to_slices,(params,sh)) ->
evaluate(Yh guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->
exists count,out=panSem.RStruct[ValWord h;ValWord count] /\YuF mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yi YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(Ycng(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(Yfe "tx")[strlit "p";strlit "len"]YAp=Some YbCz.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbCx)(before_mark(Yfe "tx")YAp)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcEu QcEv QcEx.

Import Qa7h Qa7k.
 
Definition Ylsr {F}(t:state 64 F)(tx:word 64):=exists n,Yj t tx 280=panSem.Word n/\w2n n<=Yjo 16.
Local Example seed_path:prefix_target YbBk[strlit "tx";strlit "t"] (Seq Y6U(Seq YflX YflY))=Some(Seq Y15 YbBl).
Proof. vm_compute;reflexivity. Qed.
Theorem Ylss {F}(b fin:state 64 F)ret tx:
mapped b ->evaluate(Seq Y6U(Seq YflX YflY),b)=(Some(panSem.Return ret),fin) ->
Ya b(strlit "tx")tx ->Ya b(strlit "t")(n2w 4) ->Ylsr fin tx.
Proof.
intros M Run Tx0 Tag0.
destruct(YgF _ _ _ _ seed_path _ _ _ _ _(reached_root _ b)Run)as(branch&last&Path&R&Slots&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(exit&Exit&MG);rewrite Run in Exit;injection Exit as<-.
assert(Tx:Ya branch(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Tx0).
assert(Tag:Ya branch(strlit "t")(n2w 4))by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Tag0).
destruct(YaD Y15 YbBl branch last ret eq_refl E)as(after&Branch&Tail).
assert(Mb:mapped branch)by(split;[rewrite(Yll _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybk(strlit "tx")Y15 eq_refl _ _ _ Branch Logic.I);exact Tx).
destruct(YbC6 _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Branch)(proj1 Mb))Ta Tail)as(Ptr&Saved).
unfold Y15 in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
assert(G:eval branch YbBj=Some(ValWord(n2w 1)))by(unfold YbBj;cbn[eval];rewrite Tag;reflexivity).
rewrite G in Branch;change(evaluate(YbBi,branch)=(None,after))in Branch.
destruct(Yhk _ _ _ _ _ _ _ Branch)as(vs&pc&ls&sh&val&mid&fin0&Args&L&Call&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mu:mapped u)by exact(YQ _(set_locals ls(dec_clock branch))_ _ Call Mb).
assert(Tu:Ya u(strlit "tx")tx)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
destruct(YbBm _ _ _ Mu Tu Body)as(cnt&Cell&Size&Room).
exists cnt;split;[|exact Size].
pose proof(f_equal fst MG)as Mem;change(memory fin=memory last)in Mem.
unfold Yj in*;rewrite Mem,Saved;exact Cell.
Qed.
Theorem Ylst {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(YAp,s)=(Some(panSem.Return ret),t) ->
exists b pre tx arr count j,reached YAp s YbD0 b/\reached YAp s Y6U pre/\Ya pre(strlit "tx")tx/\
FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\
Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yo s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\YfmA b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->YuF pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),
YuF pre arr(w2n count)lo hi ->hi+7<=w2n tab ->
exists key,ret=ValWord tx/\Yj t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\
(Yj t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab/\Ylsr t tx).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(YgF _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(Yrs _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(Yll _ _ _ _ R1);apply M|rewrite(YbD _ _ _ _ R1);apply M]).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAw _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YQ _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgF _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(Yll _ _ _ _ Rb);apply M|rewrite(YbD _ _ _ _ Rb);apply M]).
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBF(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YQ _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(YgF _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbCb _ _ _ _ _ _(@YbCw F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbD1 _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yab h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(Yll _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(Yrs _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Yrs _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct Yfm8 as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct Yfm7 as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(YfmF _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(YfmJ F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(Yflm second pre tx h(w2n n) (Yab h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(Yflr pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yj;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(Yhmc pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)
as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(YhmZ second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(YhmX first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yj in Is4;rewrite EndMem in Is4.
change(Yj last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yq by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yj b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;split;[exact Lower|split;[exact Upper|]].
destruct(Ylss pre last ret tx Mp End Tp NameTag)as(cnt&Cnt&Size);exists cnt;split;[unfold Yj in*;rewrite EndMem;exact Cnt|exact Size].
Qed.
Theorem Ylsu {F}(s t:state 64 F)ret src bytes base:
mapped s ->Y8 s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->
Yo s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->
evaluate(YAp,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\
(Yj t base 0=Word(n2w 4) ->w2n src<=w2n key/\Ylsr t base).
Proof.
intros M A P L H Pos Fit Run;destruct(Ylst s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag)as(T1&T2&T3);split;[lia|exact T3]]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
Import Qad QbIt QaWG QbIp QbIs Qbf Qdi.
Import alignment.
Import QuJ Qbx QaY.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QbIn QbIr QbId Qwl QcEy QcEz.
Theorem Ylsv {F}(s t:state 64 F)rv p len base:
mapped s ->Y8 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Yo s base ->w2n p+w2n len<=w2n base ->evaluate(Ynk,s)=(Some(panSem.Return rv),t) ->
exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\
(Yj t base 0=Word(n2w 4) ->w2n p<=w2n key/\Ylsr t base).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YAp,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YAp,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(ProofBatch0118.QcEz.Yhmf(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:Y8(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(Ylsu(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(Yhmg _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import Qan QF7 QcEz QLK QcF0 QaV3 QPB QcF1 QcF2.
Theorem Ylsw {F}(start u:state 64 F):
mapped start ->reached QG.entry_call start YJH u ->
(forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->YyJ iter) ->
exists iter p len base key,reached Ydv iter YJH u/\reached QG.entry_call start Ydv iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\
(Yj u base 0=Word(n2w 4) ->w2n p<=w2n key/\Ylsr u base) /\w2n YG<=w2n base/\exists next fp sp,YaL u next fp sp/\YbI next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcF1.Yhmm start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(Yhml iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynk,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(ProofBatch0118.QcEz.Yhmf(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:Y8(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(Ylsv(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(Ycrf(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)
as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yj in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold Ylsr,Yj in*;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaL;rewrite G;exact Last|auto].
Qed.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 QmP QaY Qbx.
Import extra.
Import QaV3 QaTg QfS Qhm Qc5.
Import asm.
Import lemmas.
Import QaM QcF2 QcF0 QPB QYb QcF3 QcF4 Qan QcF5.
Theorem Ylsx {F}(start en:state 64 F)lower tx:
mapped start ->reached QG.entry_call start Yal en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
Ya en(strlit "tx")tx ->Yj en tx 0=panSem.Word(n2w 4) ->Ylsr en tx.
Proof.
intros M R Cut Input Name Is4.
destruct(Ycqa start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start Ydv iter ->reached Ydv iter YJH u ->YyJ iter).
{ intros iter Site To;apply Input;[pose proof(YaE _ _ _ _ To);lia|exact Site]. }
destruct(Ylsw start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(Yhmr u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
assert(I4:Yj u tx 0=Word(n2w 4))by(unfold Yj in*;rewrite<-Mem;exact Is4).
destruct(proj2(Typed I4))as(cnt&Cnt&Size);exists cnt;split;[unfold Yj in*;rewrite Mem;exact Cnt|exact Size].
Qed.
End QdvJ.

Module QdvK.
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
Import QG QJ QQ Qn1 QN QT Qab Qaa Qaj Qau QU Q26 Qam Qu2 Q33 Q7q QRY Qch Q7d Qbr QNy QaN Q28 QB4 Qka QSr QaM Qai Qae Qad Q4V Qaw Qag QdJ Qan Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfe "sender").
Local Abbreviation price:= (Yfe "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QddL QmJ Q2N QY Qa7i Q6s QddM QZ QaXN Q71.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QddM QddN QcFH QaXN.

Import QddN QduU QdvE QdvJ.
 
Definition Ylsy {F}(s:state 64 F)(tx:word 64):=Yj s tx 0=panSem.Word(n2w 4) ->exists n,Yj s tx 280=panSem.Word n/\w2n n<=YlsW.
Lemma Ylsz {F}(p en:state 64 F)tx hp:
Y9J en tx ->Yo en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->w2n tx+400<=w2n hp ->
YlsY p tx ->(Yj en tx 0=panSem.Word(n2w 4) ->Ylsr en tx) ->Ylsy en tx.
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words Room Fund Seed Is4.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=280 ->Yj p tx i=Yj en tx i).
{ intros i B;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Seed Is4)as(c&Cell&Size);exists c;split;[exact Cell|].
refine(Fund _ a n widths c _ Size _ _ Len K _);try(rewrite Header by lia;assumption).
apply(YbCC(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
Local Example environment_path_slots:
first_before(Yfe "price")YeB(Yde false)=Some YfP/\
spine_slot YeB(strlit "tx")(Yde false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ylt0 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
Yhne e bs pl rows n bo arr/\YoV e bs bo arr/\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
YSZ e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\
Yo en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(YgQR e decoded(fun key=>w2n YG<=w2n key) /\YhnZ e decoded ts) /\2701132496<=w2n decoded/\ (Ylsy en decoded/\forall h,Yo e h ->w2n decoded+400<=w2n h).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&Oo&Room) &Al&KR).
destruct(Ywy(Yfe "price")YeB _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhoZ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YhnY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yc6 bo arr) ->
YmN(YhnX bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:YGq e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhnf e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhnS e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc6 bo arr)a(Range _ _(conj eq_refl eq_refl))
ltac:(unfold YB,Yc6;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yxv _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbC _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold YB;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhnd start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)
as(next&ef&esp&Ep&Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:Ya p(strlit "tx")decoded).
{ unfold Ya in Et|-*;rewrite(Yxv _ _ _ _ _(strlit "tx")Tail eq_refl)in Et;exact Et. }
destruct(YhnM start en lower decoded M At Te Input Named)as(_&Pre&_).
assert(Low0:2701132496<=w2n decoded)by(change(2701132496<=w2n bs)in Sponge;lia).
assert(Hcap:w2n hp<=2952790016)by(clear -Oo;unfold YbI in Oo;change scratchStart with 2952790016 in Oo;destruct Oo as(? & ? & ? &_);lia).
split;[|intros h1 H1;unfold Yo in H1;rewrite(proj1 Ep)in H1;injection H1 as<-;lia].
refine(Ylsz p en decoded hp Pre(proj1 Ap)_ Room(Ylsa start m p decoded M Rm Head TpName _)
(Ylsx start en lower decoded M At Te Input Named)).
2:{ intros off I;rewrite(proj2(path_mapped _ _ _ _ M Rp));apply(Qal4.Ydk3 decoded off);
[change sourceBase with 2701131776;lia|destruct I as[<-|[<-|[]]];reflexivity|change scratchStart with 2952790016;destruct I as[<-|[<-|[]]];lia|exact Al]. }
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(Yhnc en e decoded hp next ef esp _(YhnO start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End QdvK.

Module QdvL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc QEH Qb0b Qjd Qb0f Qaf Qb0e Qb0s Qch Qao Qb0c QB4 Qb1r Qbw Qbg QaN Qkd Qka Qb0t Qbh Qsk Qbr.
Import alignment.
Import Qb1s QZ Qa2 QcH QcY Qdx Qeq Qax Qdd Qow Qae Qaw QbJ QDZ Qw5 Qbw QAv QdP Qah QagK Qasn QaO Qex QfE QyZ Qcb Qb0q Qo0 Qbc Qan Qa1 Q1P Qb1t QyI Qcc Qb1w Qb1u Qb1v Qag Qbh Qb0e Qka Qb0b Qb1r Qbg Qbr QB4 Qb0c Qb0f Qb0t Qb0s Qch QaN QcU QcG QEH.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qay QcN Qgf Qqr QBa QeT QfK Qg0 Qlt Qdj Qys Qxy Qsp QaH QsS Qah QbU QfB Qwd Qdl QqZ QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL Q9t Qxd QaD QS5 Q0F Q4v Q5E Qa2 Qds QtA Qel Qoo QaT QGR Q1P Qb0f Qkd Qb0r QFz QAV QaP Qbf Qn1 Qa7 Qb0s QB4 QG Qcc QcU Qad QtS QmY Qb0t Qbw Qb0u Qb1s Qb1t Qb1u Qb1v Qjd QEH QyI QJQ QiK Qb0b Qb0e Qka Qbh.
Import extra.
Import QG QJ Qax Qbl QQ Qql QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 QdJ Qjp QdE QbV QrZ QaS QfO Qao Ql3 QcY QbN Qaj Qau Qaf Qaa Qag Qbv QaM Qn1 QFf Qan Qcb Qj2 QEH Qb1y Qb27 Qb26 Qjd Qb2E Qad Qaq Qb2G Q3S QiK Qbh Qa7 Qb0t QB4 QNy QaN Qbr Qbf Qb1x Qav Qai QEU QQK Qb2W Qb2X Qb2U Qvp QRY Qb2R Qb2d Qah Qka Qam Qb2f Qb2k QaNb Qb2g Qb0c Qb0e QBa QbQ Qal4 QZ Qb2I Qb1u Qb1w Qb1t Qb1s Qb2r QQS Qa2 QYM QdZ QcH QoO QaG Qb3B.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb1o.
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
Import QU QcFS QcFT QaN Qan Qcb QQ Qad Qae QZ QYM Qjd QoO QY QJ Qaf QN Qow.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcFW QdvE.
 
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad:word 64)(X:word 64->Prop)(Rq:(word 64->word_lab 64)->Prop).
Hypothesis Agree:forall m m',(forall a,X a ->m' a=m a) ->Rq m ->Rq m'.
Hypothesis Mt:mapped t.
Hypothesis Ht:Yo t h.
Hypothesis Lt:w2n h<=w2n Yz.
Hypothesis Layout:Yb4 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:forall x,X x ->w2n YG<=w2n x.
Hypothesis Below:forall x,X x ->w2n x+8<=w2n h.
Hypothesis Good:YtJ Yhni t.
Local Abbreviation body:=Y29.
Local Abbreviation P:=(fun u:state 64 F=>Rq(memory u)).

Lemma slot_same(u v:state 64 F):Yy v=Yy u ->P u ->P v.
Proof. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.

Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YM2 _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y4D p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YC7 no_mark Y4D call_clean_calls _ _ _ _(YP _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y4D f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(Yeq call_mark Y4D call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT call_mark Y4D call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma listed_dest_fresh q f args u y:reached body t q u ->YN q f args ->Y6Y f args=Some y ->memb y call_names=true ->
exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yz.
Proof.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->Yefz f=true ->
exists hp,Yo s hp/\w2n h<=w2n hp<=w2n Yz).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(Yo9 Yeg9 body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yegj body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.

Lemma listed_sponge q u:reached body t q u ->Yb4 u st pad YG.
Proof.
destruct listed_checks as(_&_&_&_&_&_&_&_&K&_).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yak _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yak _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->
exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwW keys k.
Proof.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(YmY _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high);
[exact(YQ _ _ _ _ Run Mt)|apply YaS|exact Lt|exact Tail].
Qed.

Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->Yhnk(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YM2 _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YC7 no_mark clean clean_calls _ _ _ _(YP _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(Yeq Yhnk clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT Yhnk clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
congruence.
Qed.

Lemma Ylt1 q x:Yhnk q=true ->
(forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->
w2n c<193 ->w2n te0+w2n c<dimword 64/\
(w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->
forall u r w,reached body t q u ->evaluate(q,u)=(r,w) ->memory w x=memory u x.
Proof. clear Agree Ht Lt Layout Above Below.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(Yhnn q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Run.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(YiH _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:Yyi(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))
by(cbn[Yyi];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(Yae5 _ _ _ u te0 Off Tu)as A.
destruct(YcM2 Yhni guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;reflexivity].
pose proof(Yhnm u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|reflexivity].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- exact(YepK _ _ _ _ W x ltac:(rewrite Ad;lia)).
- exact(YelY _ _ _ _ x W ltac:(rewrite Ad;lia)).
Qed.

Lemma slot_memcpy q args:List.In q Yhng ->Yegm q=true ->YN q(strlit "memcpy")args ->
YcE body t P q(strlit "memcpy")args.
Proof.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yeh6 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeh6 Yhng))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb0u.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(Yege u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[YegY map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(Yegp _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yegk in Sh;destruct(YegW d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:Y6Y(strlit "memcpy")(d::rest)=Some y)by(unfold Y6Y;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(Yegf u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(Yeh7 u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);
split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
exact(Agree _ _(fun x I=>Keep x(Below x I))Pu).
Qed.

Lemma slot_keccak q args:Yegm q=true ->YN q(strlit "keccak256")args ->
YcE body t P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(Yege u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[YegY map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yegp q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y6Y(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yegg u v _ b ls rt ret st pad X(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a I;pose proof(Above a I)as Above1;change(w2n YG)with 2701132496 in Above1;lia)
ltac:(intros vs o Av N2;rewrite(Yegq u y a1 a2 p vs o Ly Av N2);
split;[change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a I;pose proof(Below a I);lia])
Run)as Keep.
exact(Agree _ _ Keep Pu).
Qed.

Theorem Ylt2:
(forall q,List.In q Yhng ->Yhnk q=true ->YdW body t P q) ->
spine_ok body t P Ylc body.
Proof.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(YefN body t P slot_same prefix_leaf _ Ylc _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YefG q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(Ydk YefG YefH q Ro u v r(YP _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YefG f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YP _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(YefH f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold Yell in Cal;destruct(Yefc f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f YefT).
{ unfold Yefc in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[YefT map List.In];tauto. }
destruct(Yefb u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:Yeg9 q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];
cbn[Yemd]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(Yo9 Yeg9 body t u q(w2n h)tracked_observer_checked(proj1 Mt)
Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(Yefy u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
exact(Agree _ _(fun x I=>Keep x ltac:(pose proof(Below x I);lia))Pu).
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem Ylt3 a:
(forall q,List.In q Yhng ->Yhnk q=true ->YdW body t P q) ->
caller_path Ylc Yjz a YuR t ->P t ->P a.
Proof.
intros Stores Path Pt;pose proof(Ylt2 Stores)as Ok.
exact(Yegv body t P Ylc
ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Yjz a _ t Path(reached_root _ _)Ok Pt).
Qed.
End Slots.

Local Example tx_kept:keeps_local(strlit "tx")Y29&&nobind(strlit "tx")Y29=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylt4 {F}(t a:state 64 F)h te tx c st pad:
mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb4 t st pad YG ->
Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+400<=w2n te ->w2n te+200<=w2n h ->
YtJ Yhni t ->Yj t tx 280=panSem.Word c ->w2n c<=YlsW ->Yj t te 152=panSem.Word(n2w 0) ->
caller_path Ylc Yjz a YuR t ->exists n,Yj a te 152=panSem.Word n/\w2n n<=YlsW.
Proof.
intros M H Lim Layout Te Tx Low Old Room Good Cell Size Zero Path;set(x:=(te+n2w 152)%w);set(y:=(tx+n2w 280)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yq;pose proof(w2n_lt h);lia).
assert(Py:w2n y=w2n tx+280)by(unfold y;apply Yq;pose proof(w2n_lt h);lia).
set(X:=fun b:word 64=>b=x \/b=y).
set(R:=fun m:word 64->word_lab 64=>m y=panSem.Word c/\exists n,m x=panSem.Word n/\w2n n<=YlsW).
assert(Agree:forall m m',(forall b,X b ->m' b=m b) ->R m ->R m').
{ intros m m' E(A&n&B&C);split;[rewrite(E y(or_intror eq_refl));exact A|exists n;rewrite(E x(or_introl eq_refl));auto]. }
assert(Fin:R(memory a)).
{ apply(Ylt3 t h st pad X R Agree M H Lim Layout)with(a:=a);
[intros b[->| ->];lia|intros b[->| ->];lia| |exact Path|split;[exact Cell|exists(n2w 0);split;[exact Zero|vm_compute;discriminate]]].
intros q InQ Site u r z At Ru Run _.
assert(Ky:memory z y=memory u y).
{ apply(Ylt1 t te X R M Te Good q y Site)with(r:=r);[|exact At|exact Run].
intros k v ->Sz;pose proof(w2n_lt h);split;[lia|right;lia]. }
destruct Ru as(Cu&Bound);destruct(Yho4 q)eqn:Other.
- apply(Agree(memory u));[|split;assumption].
intros b[->| ->];[|exact Ky].
apply(Ylt1 t te X R M Te Good q x Site)with(r:=r);[|exact At|exact Run].
intros k v ->Sz;cbn[Yho4 Yyi]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>Yhnk q&&negb(Yho4 q))Yhng)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
split;[rewrite Ky;exact Cu|].
pose proof(slot_te_in_root t M _ _ u At eq_refl)as Lr.
pose proof(YiH _ _ _ _ _ tx_kept Lr)as Ltx.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_).
pose proof(YiH _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya in*;rewrite Ltx;exact Tx).
assert(Eu:Ya u(strlit "te")te)by(unfold Ya in*;rewrite Lte;exact Te).
destruct r as[r|].
{  
destruct Bound as(n&Bx&Bn);exists n;split;[|exact Bn];rewrite<-Bx;f_equal.
unfold copy_count in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u(increment _ _))as[[[ad]| |]|];try(injection Run as _<-;reflexivity).
destruct(eval u _);[|injection Run as _<-;reflexivity].
destruct(mem_stores _ _ _ _);[discriminate Run|injection Run as _<-;reflexivity]. }
destruct(Yhny u z Run)as(te' &n&Te' &Read&Store).
unfold Ya in Eu,Te';rewrite Eu in Te';injection Te' as<-.
exists n;split;[exact Store|].
assert(V:memory u y=panSem.Word n).
{ change(eval u(panLang.Load One(increment(strlit "tx")(n2w 280)))=Some(ValWord n))in Read;cbn[eval]in Read.
rewrite(Ybd u _ tx(n2w 280)Tu)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
fold y in Read;destruct(classical_dec _);[|discriminate Read];injection Read as E;destruct(memory u y);congruence. }
rewrite Cu in V;injection V as<-;exact Size. }
exact(proj2 Fin).
Qed.
End QdvL.

Module QdvM.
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
Import QB4 QNy Qbw Qan Qcb Qad Qae QZ QoO QRY QU QcFS QcFT QcFU Qci Qbr Qam QGR Qa2 Qel Qka QaN QQ Qaa QJ Qaf QY QN Qow Qjd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcFX QcFY QEH QcFZ QbX6 QbX5 Qb1p Q0b QaY QbWo QNK Qb1y QfO QG Qai Qab Qjd QYM Qox Qao Ql3 QcY Qa2 Qax Qdx Qft QbWq QcG QaM QT Qcv Qdy QDZ QcFa QdvE QdvK QdvL.
 
Theorem Ylt5 {F}(start e a:state 64 F)lower tx te:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YtJ YnU e ->YtJ Yhni start ->
reached QG.entry_call start Yd9 e ->caller_path Ylc Yjz a Yd9 e ->
lower<=clock a ->Ya e(strlit "tx")tx ->Yo e te ->w2n YG<=w2n tx ->
w2n tx+400<=w2n te ->Ylsy e tx ->
(forall u array,caller_path YCZ Yng u Yd9 e ->Yo u array ->
exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->
Ya a(strlit "te")te/\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\exists c,Yj a te 152=panSem.Word c/\w2n c<=YlsW.
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Quota Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(Ywy _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(Ywy _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YhoG _ _ _ t Yng u Off address_array_route PT)as Route.
destruct(Ybwm start u Yng M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YhoI start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(YhoO e u te Me Hte PE)as Teu.
destruct(YgPr start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(Ybx7 start e Yd9 M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yo in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yz)by exact Limit0.
pose proof(YhoE e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(YhoK u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(Yxv _ _ _ _ _ _ PT TxS),(Yxv _ _ _ _ _ _ PE QbX6.environment_tx_slot);exact Tx. }
assert(Head:forall off,off<=280 ->Yj t tx off=Yj e tx off).
{ intros off Hoff;unfold Yj;set(y:=(tx+n2w off)%w).
assert(Py:w2n y=w2n tx+off)by(unfold y;apply Yq;pose proof(w2n_lt te);lia).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(Ybwj u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(Yeld b t array y Mb Arr ltac:(lia)Build),Mem.
exact(YgQa start e u y te M Re PE Hte ltac:(lia)Hlim). }
pose proof(Yels start e YuR t M Base Re
(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcM2 Yhni guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(Yxv _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YuR t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yab array(n2w((n+1)*8)))in*.
assert(Ft:YjA(Yks(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ym9 YuR t(w2n stop)(proj1 Mt)NoInit(Yfe "m")ExM Marks Pure Ft Yjz a
(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
destruct(classic(Yj e tx 0=panSem.Word(n2w 4)))as[Is4|Tag].
- destruct(Quota Is4)as(c&Cell&Size).
exact(Ylt4 t a _ te tx c _ _ Mt Ht EndLim Lay Tet Txt Low Old ltac:(lia)Gt ltac:(rewrite Head by lia;exact Cell)Size Zero PA).
- exists(n2w 0);split;[|vm_compute;discriminate].
exact(Yho8 t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low ltac:(lia)ltac:(lia)ltac:(rewrite Head by lia;exact Tag)Zero PA).
Qed.
End QdvM.

Module QdvN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QcFR QcF5 QcFa QcFc QcFZ QcFb QcFS QbX5 Qox QoO Qjd Qaw1 QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd QcFe.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcFv QdvE QdvK QdvM QdvG.
 
Theorem Ylt6 input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeB Yd9 e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
caller_path Ylc Yjz a Yd9 e ->lower<=clock a ->
exists te,Yo e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\exists c,Yj a te 152=Word c/\w2n c<=YlsW.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(Yhob input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Quota:Ylsy e tx/\forall h,Yo e h ->w2n tx+400<=w2n h).
{ destruct(Ylt0 input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(_&_&_&_&tx1&ts1&_&Tx1&_&_&_&_&_&Qn&Hq).
unfold Ya in Tx,Tx1;rewrite Tx in Tx1;injection Tx1 as<-.
pose proof(proj1 Band)as Sz;pose proof(w2n_lt top).
assert(K:forall off,off<=280 ->Yj e tx off=Yj en tx off).
{ intros off Hoff;unfold Yj;apply Words;rewrite Yq by lia;lia. }
split;[unfold Ylsy;rewrite !K by lia;exact Qn|exact Hq]. }
destruct Quota as(Quota&Hq);specialize(Hq te Hp).
assert(Gs:YtJ YnU start)by(change(gl_map YnU(locals s0));rewrite(YhoT _ _ _ D);apply YcLv).
pose proof(proj1(YcM2 YnU guest_sizes_good QG.entry_call start Yd9 e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(Ylt5 start e a lower tx te M B U P Ge(YhoU input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Quota).
intros u array Ou H;destruct(Ywy _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(YYB _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(YhoS start en e u lower tx top array M B U P Input At ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)
as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcEq QiE QiK Qcc Qcr.
Import words.
Import asm.
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo Qam Qay QaZ Qav QkH QPk Qwl Qb0 QmP QaY Qbx QLK Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM Qai QMx Qlz Qxr QiK QoG QUV Qcc QcEr QcEs Q9A QpR QcEV.
Open Scope N_scope.
Import QsI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QPQ QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QcEL QcEM QcEN Qxr QJQ QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QcEO Qb2s QPn QE5 QHa QeG QaC QcEP QoG QcEQ QcER Qmb QcET QMD QaR QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QZ QaH Qcw QaO.

Import QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qc1 Qam QaV QbL QaB Qn1 QcEL QJQ.

Import Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QcEV QcEU QQS Q27 Qtc QgK Qb1 Qar Qez Qan Qad Qdu QG QJ Qa7 Qbv QeJ Qaa Qav QaM Qai QbR QU QN QT QQ Qaj Qaf Qab QeG QPQ QEH Qjd Qb2s Qae QsI QgE QcW QaA Qmb QY QMD QHa QE5 QcEn QcEo QcEp QcEq QiE QiK Qcc Qcr.
Import words.
Import asm.
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch QeJ Qao QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ Qmo QaZ Qav QkH QPk Qwl QaY Qbx Qpp QZm QYb QIM Qaa Qa4 QbE QaV Qac QaM QMx Qxr QiK QUV QcEr QcEs Q9A Qb2d QbX7 QcEF QcEt QcE8 QcFN QcDz QaT Qax Qkd Qbk QcFP QcFQ QcF5 QcFa QcFc QcFZ QcFb QcFS QbX5 Qox QoO Qjd Qaw1 QgE QXf QPn QQK Qcj Q46 QcFK QcFJ Qlz QRF Q8o QSM Qgx Qah QeE Qa9 QjY QcF3.

Import QcFL Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU.


Import Qb2s QcFR QpR QcF6 QcFI QPB QLK QmP Qb0 QbX0 QcFO QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QHa QcFo QcFq QcEQ QoG QSE QRk QcER QcFv QcFe QSz QcFd QcFw QcFx.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcFw QdvG.
Theorem Ylt7 input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkF bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbP first bo arr pl rows n bs ws ->Y72 start first bs pl rows n bo arr ->
Yn4 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yal pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeB Yd9 e(Yde false)mid ->lower<=clock e ->
caller_path Ylc Yjz a Yd9 e ->caller_path Ylc Yjz a(Yde false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YSZ e) ->
forall sc,reached QG.entry_call start YcS sc ->lower<=clock sc ->
exists msg te,Ya sc(strlit "m")msg/\Ylsg sc msg te.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexf start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUO start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
refine(Ylsj input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables _).
intros e PathE TimeE.
assert(Body1:forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->Yf3 first bo arr pl rows n bs ws u ->Yf3 first bo arr pl rows n bs ws v)
by(intros u v r Ru Ev Tv Gu;exact(Body u v r Ru Ev ltac:(lia)Gu)).
destruct(Yhou input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
Body1 Spans Mf Seed Low Sponge BsBo BoArr Code en mid e Ren Fresh PathE TimeE)as(_&RS&_&_).
split;[exact RS|intros a Way Ta].
exact(Ylt6 input ctxt s0 k first en mid e a lower bs pl rows n bo arr ws D U P Init
Body1(fun iter T I=>proj1(Spans iter T I))Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code Way Ta).
Qed.
End QdvN.

Module QdvO.
Import Qc2u.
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
Import QT Qah QU Qcc Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiK.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac Qcy Qam Qab QaM QU Qew QdK Qan Qaz Qby Qer QeC QaB QkN Qcn Qwo QbPv Qxl QvQ QwL Qis QjC QjJ Qnh QjS QeA Qb5 Qb0 Qdw Qa9 Qca Qaq Qdq Qev QfA Qjj QbRP QbRO QtI Qcc QwO QfP Q0n QcDy QZr QiK QpN QWP Q9A QpR QPB QIb QcFo QSE Qlr QqU QRd QcFy QcFz Qv9 QIW Qug QFP QcH6 Q4B QcH7 QbWY QIZ QcHC QLW QTl QcHE QcHF QcHG QcHH Qc2t QNh QcHI QcC1 QbXE QcBo QaC Qa7 QHa QcHJ QlU QCA Qd0 QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdGL QdvG QdvN QdvH.
 
Theorem Ylt8 input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YhsN eligible start(lower+1) ->Ylsm start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhrq input ctxt s0 k sc(lower+1)D U P Site Time)
as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekL input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y8Y input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhp1 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexi input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yf3 b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YP6 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YW1 start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXh input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yak _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yak _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydj Yn5=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj2,b)=(None,bret) ->lower+1<=clock bret ->
(Yf3 b bo arr pl rows n bs ws b/\YjN b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws bret/\YjN bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj2 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y13 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkH b Yjl h ->evaluate(Ygr,h)=(None,hret) ->lower+1<=clock hret ->
(Yf3 b bo arr pl rows n bs ws h/\YjN h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws hret/\YjN hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjl h Ygr h).
{ change(reached(Seq Ygr YhJ)h Ygr h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y13 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->lower+1<=clock init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(Yhs6 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(Yexw b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo)
by(intros init R;pose proof(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhrr start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfG start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yal x ->lower+1<=clock x ->
Yf3 b bo arr pl rows n bs ws x/\YjN x bs bo).
{ intros x Rx Tx.
exact(Yexv start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->Yf3 b bo arr pl rows n bs ws u ->Yf3 b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey3 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yal pre ->lower+1+1<=clock pre ->
YkF bo arr pl rows n bs(fun c=>c=ws)pre ->YjN pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhrv input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(Ylt7 input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem Ylt9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yhu start(lower+1) ->Ylsm start(lower+1).
Proof.
intros D start U P Res.
refine(Ylt8 input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTB input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQn YkN sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhi0 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yhhg YkN sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QdvO.

Module QdvP.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Import extra.
Import QF1 QbI1 Qjd Qdz Qbi Qbh Q6c QzG Qbg Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH QeT QcC Qqr Qgb Qfj Qlt Qay Qjd.
Import list.
Import extra.
Local Opaque evaluate Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QnP Qqv Qao Qce QbX QbZ Qbn Qau Qe3 QZ QY Qdk Qb7 QaN Qaa QJ Qaf QG QQ QN QT Qab Qfc QU Qaj Qai Qbi Qa3 Qag Qac QaL QaiH QMH QiW QWM QJJ QaF3 Qnc QjH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QyC QacM Q8M QgI Qbg QcD QbJt Q6a Qck Qax QbLT QUE Qtm QaR QzG Qad QhR Qc0 Qae QaF QaG.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Q8M Qqv Qjq QaF QQ7 QdR QaBO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdk QJ QT QN QQ QY Qtm QbZ QaF Qf8 QCk.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QyC Qbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdk Qnc QcP QbE Qck QaEz Qaf Qao QaT Qax Qfa QaL Qam QCW QaF3 Qag Qac Qaa QQ.
Local Opaque evaluate Yi guestAst.

Import QbQ Qaq Qib QaS QaY QdMJ Q9x QbNq Q6a QbPe QbZ Qap Qmb QdvE QdvG QdvH.
Local Opaque evaluate Yi guestAst.
 
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YltA {F}(s t:state 64 F)tab stop e te Q:
mapped s ->Ya s(strlit "written")tab ->Yo s stop ->aligned 3 stop ->w2n stop<=w2n Yz ->
YGN s stop tab 20 24 Q ->88<=w2n te ->w2n te+200<=w2n tab ->sourceBase<=w2n tab ->
evaluate(Yfi6 e,s)=(None,t) ->
locals t=locals s/\heap_ready t/\(exists h,Yo t h/\w2n stop<=w2n h) /\forall a,YB te 200 a ->memory t a=memory s a.
Proof.
intros M W Hp Al Lim Owned Lt Below Src Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(QbD.Ye9 val(eq_sym Shape))as(k& ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")k/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
destruct Owned as(ks&ns&ord&half&pos&next&_&Ready& (Nx0&Nx1) &Twice&Min&_&_&_&End).
pose proof Ready as((((TL&NR&ORoom) &KL&KN&_) &_) &_).
pose proof(YGk(w2n stop)en u _ M(ex_intro _ stop(conj Hp(conj(N.le_refl _)Lim)))Body Logic.I)as(h&Ph&Grow&Fit).
pose proof(YYn en u _ M(ex_intro _ stop(conj Hp Al))Body Logic.I)as(h' &Ph' &Ah).
rewrite Ph in Ph';injection Ph' as<-.
split;[reflexivity|split;[exists h;split;[exact Ph|split;[|split;[exact Fit|exact Ah]]]|split;[exists h;split;[exact Ph|exact Grow]|]]].
{ assert(Tb:w2n tab<=w2n stop)by lia;exact(N.le_trans _ _ _ Src(N.le_trans _ _ _ Tb Grow)). }
intros addr In;refine(Yble en u tab ks ns ord pos 20 24(2*half)next stop k(n2w 1)rv te 200 M Hp _ Lim _ T K V _ Lt _ _ _ Body addr In);
try lia.
- right;split;[unfold Yky;auto|split;[exact Ready|split;[exact Nx0|split;lia]]].
- unfold YnB,YU;repeat split;left;lia.
Qed.

Lemma YltB {F}(s t:state 64 F)k sh e q r g:follows_route(declaration_tail::r)(Dec k sh e q)s g t ->
exists v,eval s e=Some v/\shape_of v=sh/\follows_route r q(set_var k v s)g t.
Proof. intros(b&u& [= <-] &E&R);inversion E;subst;eauto. Qed.
Lemma YltC {F}(s t:state 64 F)a b r g:follows_route(seq_second::r)(Seq a b)s g t ->a<>b ->
exists mid,evaluate(a,s)=(None,mid) /\follows_route r b mid g t.
Proof. intros(c&u& [= <-] &E&R)Ne;inversion E;subst;[contradiction|eauto]. Qed.
Lemma YltD {F}(s t:state 64 F)k sh f args q r g ps b0 rt0:follows_route(binding_tail::r)(DecCall k sh f args q)s g t ->
code s=Yi ->FLOOKUP Yi f=Some(ps,(b0,rt0)) ->b0<>q ->
exists ls rt v mid,QJ.entry_call s f args b0 ls rt/\evaluate(b0,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
shape_of v=sh/\follows_route r q(set_var k v(set_locals(locals s)mid))g t.
Proof.
intros(c&u& [= <-] &E&R)C D Ne.
assert(Body:forall p ls rt,QJ.entry_call s f args p ls rt ->p=b0).
{ intros p ls rt(vs&_&L&_);exact(Yai _ _ _ _ _ _ _ _ _ C D L). }
inversion E;subst.
- exfalso;match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Body _ _ _ H);congruence end.
- match goal with H:QJ.entry_call _ _ _ ?p _ _|-_=>pose proof(Body _ _ _ H)as X;subst p;eauto 10 end.
Qed.
Lemma YltE {F}(s t:state 64 F)tab stop te Q:
mapped s ->Ya s(strlit "written")tab ->Yo s stop ->aligned 3 stop ->w2n stop<=w2n Yz ->
YGN s stop tab 20 24 Q ->88<=w2n te ->w2n te+200<=w2n tab ->sourceBase<=w2n tab ->w2n tab<=w2n stop ->
evaluate(YfjP,s)=(None,t) ->
locals t=locals s/\heap_ready t/\(exists h,Yo t h/\w2n stop<=w2n h) /\forall a,YB te 200 a ->memory t a=memory s a.
Proof.
intros M W Hp Al Lim Owned Lt Below Src Tb Run.
unfold YfjP in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s Q6c.recipient_guard)as[[[w]| |]|];try discriminate Run.
destruct(bool_decide(w=n2w 0));cbn[negb]in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
split;[reflexivity|split;[exists stop;split;[exact Hp|split;[exact(N.le_trans _ _ _ Src Tb)|auto]]|split;[exists stop;split;[exact Hp|apply N.le_refl]|reflexivity]]].
- exact(YltA s t tab stop YfjO te Q M W Hp Al Lim Owned Lt Below Src Run).
Qed.
Definition YltF:=[declaration_tail;declaration_tail;declaration_tail;binding_tail;seq_second;binding_tail;seq_second;binding_tail;declaration_tail].
Definition count_mark(p:prog 64):=match p with
|Dec n _(panLang.Load _(Op _[Var _ v;Const c]))_=>bool_decide(n=strlit "n") &&bool_decide(v=strlit "te") && (w2n c=?152)|_=>false end.
Example count_route_checked:unique_route YltF count_mark Ycs Yke7.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YltG:=Yh guestFn_u256_is_zero.
Definition Yblv:=Yh guestFn_htab_new.
Example count_bodies:
FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yblv,One)) /\
exists ps,FLOOKUP Yi(strlit "u256_is_zero")=Some(ps,(YltG,One)).
Proof. vm_compute;split;[reflexivity|eexists;reflexivity]. Qed.

Lemma YltH te a:w2n te+200<=dimword 64 ->a=(te+n2w 152)%w ->YB te 200 a/\w2n a+8<=w2n te+200.
Proof. intros B ->;unfold YB;rewrite Yq by lia;lia. Qed.
Theorem count_at_site {F}(s u:state 64 F)ev msg te n hp:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=Word msg ->Yj s msg 8=Word te ->
Yj s te 152=Word n ->heap_ready s ->Yo s hp ->w2n te+200<=w2n hp ->88<=w2n te ->
follows_route YltF Ycs s Yke7 u ->forall w,eval u Yke5=Some(ValWord w) ->w=n.
Proof.
intros M Ev Cm Ct Cn(h&Hp&Src&Lim&Al)Hp' Room Lt Route w Rd.
unfold Yo in Hp,Hp';rewrite Hp in Hp';injection Hp' as ->.
assert(Dw:w2n te+200<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YltH te _ Dw eq_refl)as(In&Low).
unfold Yj in Cn.
rewrite written_prefix_shape in Route;unfold YltF in Route.
destruct(YltB _ _ _ _ _ _ _ _ Route)as(v1&E1&Sh1&R1);clear Route.
destruct(Ye9 v1 Sh1)as(m& ->).
destruct(QpJ.Yb5I _ _ _ E1)as(a1&A1&_&V1).
assert(a1=(ev+n2w 112)%w).
{ change(eval s(Op asm.Add[Var Global(strlit "ev");Const(n2w 112)])=Some(ValWord a1))in A1.
cbn[eval extra.OPT_MMAP option.OPTION_BIND]in A1;rewrite Ev in A1;cbn in A1;injection A1 as<-;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
subst a1;unfold Yj in Cm;rewrite Cm in V1;injection V1 as<-.
destruct(YltB _ _ _ _ _ _ _ _ R1)as(v2&E2&Sh2&R2);clear R1.
destruct(Ye9 v2 Sh2)as(m& ->).
destruct(YIq _ _ _ _ E2)as(p&Lp&V2).
unfold Ya in Lp;cbn[set_var set_locals locals]in Lp;rewrite FLOOKUP_UPDATE in Lp;injection Lp as<-.
change(Yj s msg 8=Word m)in V2;rewrite Ct in V2;injection V2 as<-.
destruct(YltB _ _ _ _ _ _ _ _ R2)as(v3&_&_&R3);clear R2.
match type of R3 with follows_route _ _ ?x _ _=>set(s3:=x)in*end.
assert(M3:mapped s3)by exact M.
assert(T3:Ya s3(strlit "te")te).
{ unfold Ya,s3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct count_bodies as(New&ps&Zero).
destruct(YltD _ _ _ _ _ _ _ _ _ _ _ _ R3(proj1 M3)New ltac:(vm_compute;discriminate))as(ls&rt&v4&mid&Enter&Run&_&R4);clear R3.
destruct(YfiA s3 _ ls rt(proj1 M3)Enter)as(_&K&C).
match type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(Y1S en mid hp 20 24 4 v4 M Hp Src Lim Al eq_refl K C Run)as(-> &stop&Created).
pose proof(QgS.YbjH en mid hp _(te+n2w 152)%w M Hp Lim ltac:(lia)Run)as Keep4.
match type of R4 with follows_route _ _ ?x _ _=>set(s4:=x)in*end.
assert(M4:mapped s4)by exact(YQ _ en _ _ Run M).
assert(W4:Ya s4(strlit "written")hp)by(unfold Ya,s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T4:Ya s4(strlit "te")te)by(unfold Ya,s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T3).
rewrite written_first_site in R4.
destruct(YltC _ _ _ _ _ _ R4 ltac:(vm_compute;discriminate))as(s5&First&R5);clear R4.
pose proof Created as(_&Al5& (Grow5&Lim5) &_).
destruct(Yfi7 s4 s5 hp stop _ M4 W4 Created First)as(G5&L5&H5&Owned&Keep5).
assert(M5:mapped s5)by exact(YQ _ s4 _ _ First M4).
rewrite recipient_prefix_shape in R5.
destruct(YltD _ _ _ _ _ _ _ _ _ _ _ _ R5(proj1 M5)Zero ltac:(vm_compute;discriminate))as(ls6&rt6&v6&mid6& (vs&_&Look&_) &Run6&_&R6);clear R5.
pose proof(YbQ 2 _ zero_reader vs _ ls6 rt6 ltac:(rewrite(proj1 M5)in Look;exact Look) (set_locals ls6(dec_clock s5))mid6 _(proj1 M5)Run6)as Data.
match type of R6 with follows_route _ _ ?x _ _=>set(s6:=x)in*end.
assert(M6:mapped s6)by exact(YQ _(set_locals ls6(dec_clock s5))_ _ Run6 M5).
assert(Me6:memory s6=memory s5)by exact(f_equal fst Data).
assert(G6:globals s6=globals s5)by exact(f_equal snd Data).
assert(W6:Ya s6(strlit "written")hp).
{ unfold Ya,s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals s5)(strlit "written")=Some(ValWord hp));rewrite L5;exact W4. }
assert(T6:Ya s6(strlit "te")te).
{ unfold Ya,s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals s5)(strlit "te")=Some(ValWord te));rewrite L5;exact T4. }
assert(H6:Yo s6 stop)by(unfold Yo;rewrite G6;exact H5).
assert(Owned6:YGN s6 stop hp 20 24(YvH YzV hp 24)).
{ refine(Q8C.YcTQ s5 s6 hp stop _ Owned _ _ _);[| |intros;now rewrite Me6].
- rewrite(proj2 M6),(proj2 M5);reflexivity.
- pose proof(evaluate_invariants _ _ _ _ Run6)as(_&_&B&_);exact B. }
destruct(YltC _ _ _ _ _ _ R6 ltac:(vm_compute;discriminate))as(s7&Second&R7);clear R6.
destruct(YltE s6 s7 hp stop te _ M6 W6 H6 Al5 Lim5 Owned6 Lt Room Src ltac:(lia)Second)as(L7&Ready7& (h7&H7&Grow7) &Keep7).
assert(M7:mapped s7)by exact(YQ _ s6 _ _ Second M6).
rewrite second_binding_shape in R7.
destruct(YltD _ _ _ _ _ _ _ _ _ _ _ _ R7(proj1 M7)New ltac:(vm_compute;discriminate))as(ls8&rt8&v8&mid8&_&Run8&_&R8);clear R7.
destruct Ready7 as(h8&H8&_&Lim8&_);unfold Yo in H7,H8;rewrite H7 in H8;injection H8 as<-.
pose proof(QgS.YbjH(set_locals ls8(dec_clock s7))mid8 h7 _(te+n2w 152)%w M7 H7 Lim8 ltac:(lia)Run8)as Keep8.
match type of R8 with follows_route _ _ ?x _ _=>set(s8:=x)in*end.
assert(T8:Ya s8(strlit "te")te).
{ unfold Ya,s8;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals s7)(strlit "te")=Some(ValWord te));rewrite L7;exact T6. }
change(follows_route[declaration_tail](Dec(strlit "auths")One(panLang.Load One(increment(strlit "te")(n2w 144)))Yke7)s8 Yke7 u)in R8.
destruct(YltB _ _ _ _ _ _ _ _ R8)as(v9&_&_& (_& <-)).
destruct(YIq _ _ _ _ Rd)as(p&Lp&V).
unfold Ya in Lp,T8;cbn[set_var set_locals locals]in Lp;rewrite FLOOKUP_UPDATE in Lp.
change(FLOOKUP(locals s8)(strlit "te")=Some(ValWord p))in Lp;rewrite T8 in Lp;injection Lp as<-.
change(memory mid8(te+n2w 152)%w=Word w)in V;rewrite Keep8 in V.
change(memory s7(te+n2w 152)%w=Word w)in V;rewrite(Keep7 _ In),Me6,(Keep5(te+n2w 152)%w ltac:(left;lia))in V.
change(memory mid(te+n2w 152)%w=Word w)in V;rewrite Keep4 in V.
change(memory s(te+n2w 152)%w=Word w)in V;rewrite Cn in V;now injection V.
Qed.
End QdvP.

Module QdvQ.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Import extra.
Import QF1 QbI1 Qjd Qdz Qbi Qbh Q6c QzG Qbg Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH QeT QcC Qqr Qgb Qfj Qlt Qay Qjd.
Import list.
Import extra.
Local Opaque evaluate Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QnP Qqv Qao Qce QbX QbZ Qbn Qau Qe3 QZ QY Qdk Qb7 QaN Qaa QJ Qaf QG QQ QN QT Qab Qfc QU Qaj Qai Qbi Qa3 Qag Qac QaL QaiH QMH QiW QWM QJJ QaF3 Qnc QjH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QyC QacM Q8M QgI Qbg QcD QbJt Q6a Qck Qax QbLT QUE Qtm QaR QzG Qad QhR Qc0 Qae QaF QaG.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Q8M Qqv Qjq QaF QQ7 QdR QaBO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdk QJ QT QN QQ QY Qtm QbZ QaF Qf8 QCk.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QyC Qbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdk Qnc QcP QbE Qck QaEz Qaf Qao QaT Qax Qfa QaL Qam QCW QaF3 Qag Qac Qaa QQ.
Local Opaque evaluate Yi guestAst.

Import QbQ Qaq Qib QaS QaY QdMJ Q9x QbNq Q6a QbPe QbZ Qap Qmb QdvE QdvG QdvH.
Local Opaque evaluate Yi guestAst.

Import QaT Qck QbC QG Qbk QdvP.

 
Definition YltI:=[seq_second;declaration_tail;declaration_tail;seq_first;conditional_yes;seq_first].
Definition YltJ:prog 64:=Call(Some(None,None))(strlit "set_delegation")[].
Example delegation_call_checked:unique_route YltI Yd3W YaY YltJ/\
YeZ Yd3W QG.entry_call=[YltJ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YltK {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start Ycs en ->
exists depth,reached QG.entry_call start YaY depth/\reached YaY depth Ycs en.
Proof.
intros C At;destruct delegation_body_origin as(Decl&Parents);destruct delegation_call_checked as(Way&Only).
destruct(Yf8 YfBn(fun _=>false)Yg1L Decl Parents
QG.entry_call start en Ycs C eq_refl eq_refl At eq_refl)
as(site&caller&Prior&Edge& [No|(f&args&ls&rt&Tag&Here&Call&Eq)]);[discriminate No|].
assert(Inv:Yd3W site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Tag).
pose proof(Yc5 _ _ _ _ _ C Prior Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct(YeF _ _ _ _ start caller Way C Prior)as(depth&Rd&Steps).
exists depth;split;[exact Rd|].
exact(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Steps)Edge).
Qed.
Theorem YltL input ctxt s0 k lower u w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ylsm start(lower+1) ->Ylsn start(lower+1) ->
reached QG.entry_call start Yke7 u ->lower<=clock u ->eval u Yke5=Some(ValWord w) ->w2n w<=YlsW.
Proof.
intros D start U P Invoked Created At Time Rd.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YeF _ _ _ _ start u count_route_checked(proj1 M)At)as(en&Ren&Route).
pose proof(QaM.YaE _ _ _ _(YdO _ _ _ _ _ Route))as T1.
destruct(YltK start en(proj1 M)Ren)as(depth&Rdepth&Tail).
pose proof(QaM.YaE _ _ _ _ Tail)as T2.
destruct(Ylsp input ctxt s0 k depth lower D U P Invoked Created Rdepth ltac:(lia))as(ev&msg&te&Active&Frame&Cm&Cases).
pose proof(path_mapped _ _ _ _ M Rdepth)as Md.
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Md);apply(Qbn.Ycf depth ev _ Md Frame);[lia|reflexivity|lia|reflexivity]).
destruct Cases as[(_&_&Ct&Zero)|((Sized&Gap&Ct& (h&Hp&Room&Low) &n&Cn&Size) &Ready)].
- exfalso;destruct(YfBp depth en ev msg Md Active Cells Cm Tail)as(te' &c&T' &C' &Ne).
rewrite Ct in T';injection T' as<-;rewrite Zero in C';injection C' as<-;exact(Ne eq_refl).
- pose proof(Yg1M depth en(proj1 Md)Tail)as Same.
pose proof(f_equal fst Same:memory en=memory depth)as Me;pose proof(f_equal snd Same:globals en=globals depth)as Ge.
assert(R2:heap_ready en).
{ destruct Ready as(h0&H0&Rest);exists h0;split;[unfold Yo in*;rewrite Ge;exact H0|exact Rest]. }
rewrite(count_at_site en u ev msg te n h(path_mapped _ _ _ _ M Ren)ltac:(rewrite Ge;exact Active)
ltac:(unfold Yj in*;rewrite Me;exact Cm)ltac:(unfold Yj in*;rewrite Me;exact Ct)ltac:(unfold Yj in*;rewrite Me;exact Cn)R2
ltac:(unfold Yo in*;rewrite Ge;exact Hp)ltac:(lia)ltac:(change(w2n Qan.YG)with 2701132496 in Low;lia)Route w Rd);exact Size.
Qed.
End QdvQ.

Module QdvR.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QvA QaP Qbl QdL7 QdL8 QdLl Q4v QaT Qck QsD QdLm.
Open Scope N_scope.
Import Q5E QduQ QduR QduS QduT QduV QddN QdMJ QdvE QdvG QdvH QdvI QdvO QdvQ.
 
Definition YltM(start:state 64 HostMemory.HostMemory):=forall s w,
reached QG.entry_call start Yke7 s ->eval s Yke5=Some(ValWord w) ->w2n w<=YlsW.
Theorem YltN:covered_starts(fun _ _ s0 k=>YltM(set_clock k s0)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U0&P0).
destruct(Ycu _ _ _ U0 P0)as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k+2);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(YzK input ctxt s0(k+2) (0+1+1)D U1 P1 Seeds1)as Systems1.
intros s w Rs Rd.
refine(YltL input ctxt s0(k+2) (0+1) (Yhw 2 s)w D U1 P1 _ _(Yos 2 _ _ _ _ Rs)_ Rd).
- exact(Ylt9 input ctxt s0(k+2) (0+1)D U1 P1 Rest).
- intros x msg Rx Tx Nx;exact(Ylsq input ctxt s0(k+2) (0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx).
- change(0+1<=clock s+2);lia.
Qed.
End QdvR.

Module QdvS.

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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QJ6.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import QWj QAG QXH.

Local Opaque grow Yl9 Ydo known YiW.
Import Q4I QdXN QdeA.
Import ListNotations.


Import Qfp Qq1 QBZ QdWt Qyj Qde7 QdXO Qdc2 Qde6 QNI Qrp QdeV QbW QdvD QdvE QdvF QdvR.
 
Local Opaque Ylse.
Definition YltO:N:=Eval vm_compute in match Ylse auth_walk auth_byte YlSB YlsW with Some n=>n|None=>0 end.
Print YltO.
Lemma YltP:YfN(Ylse auth_walk auth_byte YlSB YlsW)YltO=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem YltQ:YklJ ->
covered_starts(fun _ _ s0 k=>Yb7 auth_byte QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)YltO).
Proof.
pose proof YltP as Q;intro O;refine(YbZ _ _ _(YaA _ _ YltN(YaA _ _ O YlE5)));intros input ctxt s0 k(Count&G&Clear)s At.
assert(Gm:List.Forall(YbV(Yh guestFn_set_delegation)s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(YbV(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(Yg2 _ _ "calculate_blob_gas_price" _ _ _(Yfi _ _ _ _(QdbT.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:YiY(Yh guestFn_set_delegation)s(YaX YlSB)).
{ refine(Qrp.put_given _ _ _(strlit "recover_authority",YlLX) (YkeN _ _ _(YLV(Yh guestFn_set_delegation)s YoL Gm))_).
refine(Yg2 _ _ "recover_authority" _ _ _(Yfi _ _ _ _(YlSA _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(YdY lean_rate(Yh guestFn_set_delegation)s)base_rates).
{ unfold base_rates;apply Ysb;[exact(Ylj _ _ _ Ge)|apply YmB|].
constructor.
- intros ps body sh D sx vs Re M H _ _ _.
assert(E:body=Yh guestFn_htab_set)by exact(f_equal body_of(eq_trans(eq_sym D)QdYI.set_declared)). subst body.
exact(YzW lean_rate _ _(Yh guestFn_htab_set)_ ltac:(vm_compute;reflexivity)(Yfi _ _ _ _(QdYH.YlGA _))sx Re M H).
- constructor;[|constructor;[exact(ws_entry _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(YzW lean_rate _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Yfi _ _ _ _ QdeT.YlSs)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Yb7 lean_rate(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(Qpb.walk_ok lean_rate _ Yg4 _ _ _(Ylj _ _ _ Ge) (YmB _ _)Rb 200%nat p[]n z W Re M H(QkL.knows_none _ z)). }
assert(Rs:List.Forall(YdY lean_rate(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(QdeU.YlSy lean_rate _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(QdeU.YlSz lean_rate _ _ account_price _ _ _(QY4.Ykis _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
refine(Ylsf auth_walk(Yh guestFn_set_delegation)s auth_byte YlSB YlsW _ _ _ _(Ygh _ _ Q)s(reached_root _ _)).
- exact Env.
- intros p n W z Re M H;unfold auth_walk in W;exact(Qpb.walk_ok lean_rate _ Yg4 _ _ _(Ylj _ _ _ Ge) (YmB _ _)Rs 200%nat p[]n z W Re M H(QkL.knows_none _ z)).
- intros z w Rz Rd;exact(Count z w(Yn _ _ _ _ _ _ At Rz)Rd).
Qed.
End QdvS.

Module QdvT.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import QdMp Qeg QdMq QbW Qjd QaP QdY Qds Qat QaE.
Local Abbreviation row:=Qag8.bloom_log_row.
Local Abbreviation rows:=Qag8.bloom_rows.

Import QdMr QGz Qc9 QmH QxA QKP QdLA QdLP QhI QdTb QdMl QXb Qll.
 
Definition YltR {F}(s:state 64 F)m:=forall v u n,eval s Ykhx=Some v ->
evaluate(Ykhy,set_var(strlit "log")v s)=(None,u) ->eval u Ykhz=Some n ->
exists nt,n=ValWord nt/\w2n nt<=m.
Theorem YltS {F}(s:state 64 F)hp out st pad front data i n:
YRm s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
i<n ->Yj9f s data n ->Yr6 front out(Yvw s data i+n2w 16)%w ->
YltR s(w2n(Qbz.Yaa(memory s)(Yvw s data i)16)).
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(Yj9k s data i v P I Read)as ->.
set(row:=Yvw s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:Qag8.bloom_inv s hp out st pad front a u).
{ refine(Qag8.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(Qag3.Y9K 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:Qcq3.bloom_inv s hp out st pad front a u).
{ refine(Qcq3.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (Qag3.Y9K 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qbz.Yaa(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(Yj9l u row 16 z L Field);unfold Qbz.Yaa;unfold a in Keep;rewrite Keep;reflexivity.
Qed.

Lemma YltT {F}(s:state 64 F)nt m:mapped s ->Ya s(strlit "nt")nt ->
Ya s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->Qc9.YbL s Ykhv(4+1000004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(Yaaj s(strlit "j")(strlit "nt")Y8v nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YF6 nt)in B.
pose proof(Ykhj nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma YltU p:forall a b,declaration_work p(a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn[declaration_work];try lia;rewrite IHp;lia. Qed.
Definition YltV:=declaration_work Qag8.bloom_log_row(1+(1000000+declaration_work Yki0(1+(4+4)))).
Theorem YltW {F}(s:state 64 F)m:mapped s ->YltR s m ->m<=1048576 ->
Qc9.YbL s Qag8.bloom_log_row(YltV+1000004*m).
Proof.
intros M Count Small.
assert(Eq:YltV+1000004*m=declaration_work Qag8.bloom_log_row(1+(1000000+declaration_work Yki0(1+((4+1000004*m)+4))))).
{ unfold YltV;replace(1+(4+1000004*m+4))with((1+(4+4))+1000004*m)by lia;rewrite(YltU Yki0(1+(4+4)) (1000004*m)).
generalize(declaration_work Yki0(1+(4+4)))as a;intro a;replace(1+(1000000+(a+1000004*m)))with((1+(1000000+a))+1000004*m)by lia;rewrite(YltU Qag8.bloom_log_row(1+(1000000+a)) (1000004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work Yki0(1+((4+1000004*m)+4))).
rewrite whole_row;apply YVP;intros v V.
apply Yzh;[intros r t j;apply(Yki1 F);exact M|].
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
unfold k;apply YVP;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt& -> &Le).
apply Yzh.
- apply(YltT _ nt);[exact Mu| | |exact Le|exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YQ _ _ _ _ Step Mu).
Qed.
Lemma YltX:YltV+4<=40000*64.
Proof. vm_compute;discriminate. Qed.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
YRm s hp out st pad front/\ YDK s logs(Yr6 front out) /\
Ynd s logs=n/\ Ya s(strlit "p")(YoE s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Definition YltY {F}(s:state 64 F)hp out st pad front logs n(total m:N):=
YRm s hp out st pad front/\ YDK s logs(Yr6 front out) /\
Ynd s logs=n/\ Ya s(strlit "p")(YoE s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\
YOt s(YoE s logs)n=total/\m=40000*(total-YOt s(YoE s logs)i).
Lemma YltZ {F}(s:state 64 F)d i n:i<=n ->YOt s d i<=YOt s d n.
Proof.
intro L;replace n with(i+(n-i))by lia;generalize(n-i)as e;intro e;rewrite<-(N2Nat.id e);induction(N.to_nat e)as[|k IH];[rewrite N.add_0_r;lia|].
rewrite Nat2N.inj_succ,<-N.add_1_r,N.add_assoc,Yj9g;lia.
Qed.
Lemma Ylta {F}(s t:state 64 F)d n:memory t=memory s ->YOt t d n=YOt s d n.
Proof.
intro E;rewrite<-(N2Nat.id n);induction(N.to_nat n)as[|k IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r,!Yj9g,IH;unfold Yj9e,Yvw;rewrite E;reflexivity.
Qed.
Lemma Yltb {F}(s:state 64 F)hp out st pad front logs n total m:
YltY s hp out st pad front logs n total m ->Qc9.YbL s rows(4+m).
Proof.
intros Init r t k E Good W.
refine(N.le_trans _(4+0+m)_(Yl5G YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row
(fun s fuel=>YltY s hp out st pad front logs n total fuel)0 _ m s r t Init E Good k W)_);[|lia].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I&Tot& ->)G NZ Live B Ok h Work.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(Yekl x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yekj in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
pose proof(YltW(dec_clock x)_(proj1 Setup)
(YltS(dec_clock x)hp out st pad front(YoE x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L)))) (proj1(proj2 Bounds i L))res u h B Ok Work)as Row.
change(memory(dec_clock x))with(memory x)in Row;change(Yvw(dec_clock x)(YoE x logs)i)with(Yvw x(YoE x logs)i)in Row.
pose proof(Yj9g x(YoE x logs)i)as Next;unfold Yj9e in Next;cbv zeta in Next.
pose proof(YltZ x(YoE x logs)(i+1)n ltac:(lia))as Grow;rewrite Tot in Grow.
pose proof YltX as Base;unfold Qbz.Yaa in*.
destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try contradiction;lia|].
destruct(YkiC(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
destruct(Y1j x u logs _ Layout Keep)as(LayoutU&_).
assert(Cn:Ynd u logs=Ynd x logs)by(unfold Ynd,Qbz.Yaa;rewrite Keep by exact C;reflexivity).
assert(Cp:YoE u logs=YoE x logs)by(unfold YoE,Qbz.Yaa;rewrite Keep by exact D;reflexivity).
assert(Same:forall j,j<=n ->YOt u(YoE x logs)j=YOt x(YoE x logs)j).
{ intros j Lj;rewrite<-(N2Nat.id j)in*;induction(N.to_nat j)as[|q IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r in*;rewrite !Yj9g,IH by lia;f_equal.
destruct(Cells(N.of_nat q)ltac:(lia))as(C1&C2&C3);cbv zeta in C2,C3.
unfold Yj9e,Yvw,Qbz.Yaa in*;cbv zeta;rewrite(Keep _ C1);change(memory(dec_clock x))with(memory x);rewrite(Keep _ C2),(Keep _ C3);reflexivity. }
exists(40000*(total-YOt x(YoE x logs)(i+1)));split;[lia|split;[|change(YI(While _ _))with 4;lia]].
unfold YltY;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybk(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybk(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|split;[rewrite Same by lia;exact Tot|rewrite Same by lia;reflexivity]]].
pose proof(YhS(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Nxt.
rewrite B in Nxt;rewrite<-word_add_n2w;exact Nxt.
Qed.
Definition clear_bloom:=YFg(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Ycm F YI clear_bloom 1000000.
Proof.
refine(Ytw F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YFg,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YWb;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Ycm F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Ytw F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qcpu.
Lemma count_by_budget {F}(s:state 64 F)logs:
64*Ynd s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YOt.
generalize(YoE s logs)as d;intro d.
generalize(Ynd s logs)as n;intro n.
rewrite<-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold Yj9e;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
YRm s hp out st pad front ->Ya s(strlit "logs")logs ->YDK s logs(Yr6 front out) ->
receipt_budget s logs<=w2n Yz ->
Qc9.YbL s(Yh guestFn_logs_bloom)118120000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=118120000000000-2000000).
assert(Q:Qc9.YbL s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzh;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,Yr6 front out a ->memory u a=memory s a).
{ intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(Y1j s u _ _ Data Preserve)as(Layout&Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yz)with 2952790016 in Budget.
apply YVP;intros n Nv p Pv i[= <-].
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd u _ _(n2w 8)Lu)(Qbz.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd d _ _(n2w 0)Ld)(Qbz.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoE u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoE u logs))d)).
assert(Init:YltY head hp out st pad front logs(Ynd u logs)(YOt head(YoE u logs)(Ynd u logs))(40000*(YOt head(YoE u logs)(Ynd u logs)-YOt head(YoE u logs)0))).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb4 u st pad front)by(unfold Yb4;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynd;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]]. }
apply(Yzh rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(Yltb _ _ _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
pose proof(Ylta u head(YoE u logs)(Ynd u logs)eq_refl)as Hb;change(YOt u(YoE u logs)(Ynd u logs))with(receipt_budget u logs)in Hb;rewrite Same in Hb;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdvT.

Module QdvU.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import Qa2 QJ Qaw QagZ Qaga.

Import QdMo QdvT QdMp Qc9.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qc9.YbL(set_locals ls(dec_clock en))p 118120000000000.
Import Qcpu.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YDK s logs(Yr6 front buf) ->
receipt_budget s logs<=w2n Yz ->
lreach(YdWb g yes no)s YdWa en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(Yki9 s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)
as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkiA _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb4 en st pad front)by(unfold Yb4 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qc9.YbL ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all:destruct(Y1j s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &Same).
2:rewrite Same;exact Budget.
assert(Shift:forall a,Yr6 front buf a ->Yr6 front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3c in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QdvU.

Module QdvV.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY.

Import Qcq4 Qagb Qcq0 Qcpu Qcpx Qcq5 QdMo QdvU Qa2.

Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
Ya s(strlit "logs")logs ->YDK s logs(Yr6 front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no)s YdWa t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qel.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qel.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjAD s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUK "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qel.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qel.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YYR(loc "cumulative_gas"),v)=(None,y))by(exact(YdWg _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEJ v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybk(strlit "start")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb4 y st pad front)by(unfold Yb4;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybk(strlit "logs")(YYR(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Yr6 front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3c in Free;rewrite Area by lia;apply W;lia. }
destruct(Y1j s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QdvV.

Module QdvW.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ Qaga Qag3 QagY Qagb Qbg QsP.

Import QT6 Qcq5 Qcq0 Qcpu Qcq4 Qcpx.

Import QdMo QdvU QdvV Qa2 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad front ->
Ya s(strlit "logs")logs ->YDK s logs(Yr6 front hp) ->
lreach(Yh guestFn_encode_receipt)s YdWa t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qel.YmY _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1j s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(Yj9q entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdWi=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdWi;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(Yki9 b t(strlit "buf")YdWi _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb4 c st pad front)by(unfold Yb4 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybd _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybd _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdWj "succeeded")(YdWj "tx_type")YdWk YdWl)head YdWa t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Yr6 front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1j s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdvW.

Module QdvX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import Qax QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.

Import QcqC QdMn QdvW QdvU.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:
mapped s ->YjA(Yks(w2n out+96))s ->YdW5 s out ->
reached Yb0 s(Yh guestFn_encode_receipt)en ->
YjAh en ->
forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->
Qc9.YbL t(Yh guestFn_logs_bloom)118120000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdX7 s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdX6 s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yki8 en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdvX.

Module QdvY.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QgV QbH QgS QfW Qco Qfh QNo QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qam Qi2 QaeK QzJ QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY Qah QRe Qan QaJ QbT QsN QnT QVn Qab Qmt Qcd QMI QMy Qaq Qad Qxe QdE QcB QRU Q2X QeW Qca Qa9 Qbk Qiz Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Qd36 Qd3R Qd3S.
Import QgE QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QaN Qao Qck QaT Qax QaD QAV Qa7 QbO Qko Qdi Qdn Qbv Qdx QcY QEb QcqC QaI QaM Qcf QvD QAk Q8w Qaf QdN Qe0 Qcpe Qdu QQo.
Import Basic HostMemory.
Import Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QBx QE6 Qfm QiJ Qyv QdMj QdMk QdvX QduH QdN6 QdMh Qld Qrp QEA QbS QkJ QEM Qam Qck Qax Qbk QaT Qao Qaa Qko Qa7 QAV Qbr QdI9.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Import QduI Qduu Qat Qcpu Qcq0 QzU QcqC.
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",118120000000000);(strlit "encode_logs",enc_price)].
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match Ymv(Yja receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YI enc+(Ylrr+rest_price).
Lemma receipt_computed:Ymv(Yja receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qc9.YbL t(Yh guestFn_logs_bloom)118120000000000) ->
Yb2 enc en rest rest_price.
Proof.
intro Bloom;refine(YWv enc en _ 2(YHM enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Yfi,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YDK en logs safe ->
Yb2 enc en rest rest_price ->Qc9.YbL en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Ylrs(strlit "bound")One(strlit "logs_encoded_bound")_ rest Ylrr rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1j en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YkSH entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(Yj9q entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YQ _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:YjF enc receipt_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YkiV Yc3 YfK)));intros input ctxt s0 k(Facts&Callers).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdX7 caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.


Print receipt_price.
End QdvY.

Module QdvZ.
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
Import QA9 Qbfx Qbrq QbiS QpV QvS Q5J QbiU Qar Qcx QZ Qap Qbh QaF QaC QaR Qba Qgn Qad Qgd QbiQ Qbii QCo QcQG QiD Qaa Qbp Qb2 Qbig QbiP Qqp Qjd QrX Qcb QvV QbMH QqP Qaq QHJ Qae QaA QcQF QIF QbWQ Qb6 QbfY QbfZ QFr QEP QU Qac QbLk QaI QmS QY QT QQ QXM Qab QJ QaV Qag QcQI QcQH QN Qct.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA Qbit QgZ QT QSg Qb06 QdC QaC QQ QJ QcQJ QcQK QcQL QcQM QcQH QXE QaI QN QG Qaz QB9 Qct QaQ.
Import words alignment.
Import QbiP QbfY QaC QcQP QiD QiX Qnw Qad Qwx QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qjl QIF Qhh Qbur QHK Qef QCe QbfY Qu4 Qm5 QgL QbT QcOc QRv QcQN QdF Qct QdI Qbc QeP QbKy QgO QbKz QDO QiX QbL0 QaxX QaxZ QDy Qw2 QTn QaV Qgo Qai QfD Qg5 QgX QN QT QJ QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap QhE Qacp Qbz Qmc Qb06 Qab QkB Qact QaQ Qb9 QY QaR QwC QbQ QaH Qbb Qaf QbKx.
Import panSem.
Import Qar Qeb QaB QT QU QQ QnT QMe Qab QJ Qac QaI QN QaQ Qae QaW QaA Qa1 Qnx Q7R QkB QhE Qb8 QajC QwC Qgr Qap Qbz QG Qai QbQj QMy QZA QMI Qbj QaR QYU Qcw Qb04 QeP Qcp Qa5 Qan QcB Qao QfM QbH QZ Qas QaqW QbMG QbZQ QbZR QOs Qg6 QaV Qaa Qaj Qau.
Import panProps.
Import QUm QWF Qaj3 Qnw Qb9J QbZT QcQG QcQI QcQJ Qwx QcQM QcQL QcQK QcQQ Qwu QcQO QcJg Qm5 QgL QbL1 QbKz QTn QaxX QbL3 QbKy Qmc QbQj QbZU Qb20 QOh QhE Qbt Qazx QdI Qbig QgO Qa8 Qyg Qc5 QHK Qjl QRv QaA Qgd QcQF QkP Qbfv QbWX Qbfw Qbrr Qbfx Q3a QbrX QbiQ Qbrf Qbrg Q5J Q7a Qb6 Qqp Q82 QUF Qdg Qar Qb8 QY QT QU Q8g QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QrK QkU QQ QkB Qbn QJ Qac Qag QcZg QcZt QcZe Q7b QcZL QcZd QMf QcK6 QCo Qb8g Q5n QcQk QcQo QeN Qkm QaI QmS QN Qaq QG Qba Qgn QmE Qaz Qad Qbp Qct Qae Qaa Qab Qjh QlB Qw6 Qd3d Qd3b QcYJ QcYI Qw2 QCF Qkt Qhh QbfY QaV Qa2 QbQQ QA9 QcQH Qby QbiS.

Import Qd3b Qb9x Qll Qci QaP QaK Q9K Qab QaG Qag QaO Qaq Qap QgM Qah Qce Qad QPV Q4n Qb9y Qy0 QGK QLI QLD QC0 Qel QDz QdZ Qpt QbQy QAA QaF Qac Qb6 QmE QMf.

Import QOe QjB Qpe QpO Qak Qay QcK Qd1 Qk8 Qxx QsJ QiP QaS Qqp Qae QZ Qix QdND Qf0 Qcy QbP QfN Qzg Qdg Qet Qbe Qa4 QaL QbB Qy1 QyT QyF Quj QEX QxM Qji Qfb Qma Qnm QcK4 QcQU QkB QbC QbY QjF QBx Q21 Qq1 QBZ QdNE QdNH QeM QeO Qfm QiJ Qlh QdE4 QvD Qxc Qpj QlB QPW QN QT QJ Qck QU QQ QY QcO QkG QbW QXb Qat QaE Qai Qd3f Qaf Qaa QAQ QbD Qao Qde Qau QdNF Qcn Qik Qln QwU Qcf QjD Q9f Qm0 QaT Qax Qam Qa2 QaX Qcm QCP QdST QdUz QdV1 Q1U QbT QdlC QWu QdlD Qdl4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD0 QdVO QBZ QcI.
Theorem Yltc:Yw3 Yjk(Yh guestFn_state_restore)QWu.YLU.
Proof.
refine(QdST.budget_inside_late 2 _ _ _ _).
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as Bs.
destruct(YgW(set_clock k s0)M Bs(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(evaluate(Yjk,fin))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ LF Top E)as End.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YjmM input ctxt s0 k 0 fin D(YjZd _ 0 Meter)U1 P1 LF Late)as(Live&_).
intros x rx t w Path Mx.
exact(QdVO.live_entry_credit x x Mx(Live x Path)eq_refl rx t w).
Qed.
Eval vm_compute in QWu.YLU.
End QdvZ.

Module Qdva.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS QcT8 Qfk Qdn QaY Qa7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM QBA QaA QaL Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QQ Qau Qaj Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar Qa8 QaC Qa7 Qaz QeG QN QT Qcc QgE Qic Qad Qb0Y Qdn QaY QQs Qh4 QJ Qaf QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYW QcT8 Qb0Y QYA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yltd {F}(start x:state 64 F):code start=Yi ->
reached Yal start Ycg x ->exists s z,clock x<=clock s/\
reached Yal start prepared s/\evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w/\reached prepared s Ycg x.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf8 _ _ _ D P Yal start x Ycg Code eq_refl eq_refl X eq_refl)
as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Edge)as T1;pose proof Edge as Ea.
apply YbMz in Mark;subst p;unfold YbMq in Edge;inversion Edge;subst.
destruct(Yf8 _ _ _ D1 P1 Yal start z YbMq Code eq_refl eq_refl At eq_refl)
as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Step)as T2;pose proof Step as Eb.
apply YbN0 in Mark;subst p.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMr in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Ye9 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf8 _ _ _ D2 P2 Yal start v YbMr Code eq_refl eq_refl R eq_refl)
as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Before)as T3;pose proof Before as Ec.
apply YbN1 in Mark;subst p;assert(Route:reached prepared s Ycg x)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_&w&W);exists w;exact(conj W Route).
Qed.

Theorem Ylte {F} mark fn body arg sites(start en:state 64 F):
YbRp mark fn body arg sites ->code start=Yi ->reached Yal start body en ->rooted mark Ymj=true ->
(forall x p,reached Yal start p x ->invokes_name fn p=true ->List.In p(YTH fn)) ->
exists p s m ls,List.In p sites/\reached Yal start p s/\Ya s arg m/\Ya en(strlit "msg")m/\
QJ.entry_call s fn[Var Local arg]body ls One/\en=set_locals ls(dec_clock s) /\reached p s body en.
Proof.
intros((D&P) &Header&_&_&Fn&Only&Args)C R Rt Sel;unfold rooted in Rt;apply andb_true_iff in Rt as(Initial&Off);apply negb_true_iff in Off.
destruct(Yf8 _ _ _ D P Yal start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRl in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Sel _ _ At Marked)as Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;pose proof Enter as Whole;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[pose proof L as L0;injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Ye9 v(eq_sym Sh))as(m& ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Section Route.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yi) (Top:reached QG.entry_call start Yal sys).
Lemma Yltf:code sys=Yi.
Proof. exact(YP _ _ C0 _ _ Top). Qed.
Theorem Yltg(x:state 64 F):
reached Yal sys Ycg x ->
exists p s z,reached Yal sys Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
reached Yal sys prepared s/\evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\
exists w,Ya z(strlit "snapshot")w/\reached prepared s Ycg x.
Proof.
intros At;pose proof Yltf as C.
destruct(Yltd sys x C At)as(s&z&Tx&Rs&Store&Same&W).
destruct(Ykzo start sys C0 Top s Rs)as(x0&u&en&zz&ret&_&_&_&_&_&_&_&_&Ru&Prep).
destruct(Ykzh start sys C0 Top YbN7 YPG u after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)
as(p&Rp&Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:YPG=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.

Theorem Ylth(x:state 64 F)msg:
reached Yal sys root_open x ->Ya x(strlit "msg")msg ->
exists en,reached Yal sys Ych en/\Ya en(strlit "msg")msg/\Yy x=Yy en/\reached Ych en root_open x.
Proof.
intros Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(Ykzh start sys C0 Top _ _ _ _ A Site eq_refl eq_refl)as(s1&At1&E1).
destruct(Ykzh start sys C0 Top _ _ _ _ B At1 eq_refl eq_refl)as(s2&At2&E2).
destruct(Ykzh start sys C0 Top _ _ _ _ D At2 eq_refl eq_refl)as(s3&At3&E3).
destruct(Ykzh start sys C0 Top _ _ _ _ G At3 eq_refl eq_refl)as(en&At&E).
assert(Path:reached Ych en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQO YbQM)en YbQM s3)in E.
inversion E;subst;match goal with R:evaluate(YbQO,_)=(None,_) |- _=>apply YbQS in R;subst end.
unfold YbQM in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQL in E2;inversion E2;subst;unfold YbQK in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.

Theorem Ylti(x:state 64 F):
reached Yal sys Ycg x ->
exists p s o ls rt child t msg,reached Yal sys Yax p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached Yal sys root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
exists en site w lw,reached Yal sys Ych en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\
List.In site[Ye1;YqY(strlit "process_message")] /\reached Yal sys site w/\
Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ych en/\reached Ych en Yax p/\reached Yax p Ycg x.
Proof.
intros At;pose proof Yltf as C.
destruct(Yltg x At)as(p&s&z&Rp&Prep&Tx&Rs&Store&Same& (snap&W0&Px0)).
pose proof(ex_intro(fun w=>Ya z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached Yax p Ycg x).
{ eapply Yn;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:YPG=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(Ykzh start sys C0 Top YbN8 root_open p YPG(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)
as(o&Ro&Edge).
assert(OP:reached root_open o Yax p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeeh o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN8 YPG=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(Ye9 v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yfs,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>
rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(Ylth o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(Ylte _ _ _ _ _ sys en process_callers C Ren eq_refl(Ykzg start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(conj(Yn _ _ _ _ _ _ EO OP)PX))))))))).
Qed.

End Route.
Theorem Yltj(start sys x:state 64 HostMemory.HostMemory):
code start=Yi ->reached QG.entry_call start Yal sys ->reached Yal sys Ycg x ->
exists p msg o ls rt child t en,
(YiNx start x p msg \/Yaov start x p msg) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
reached Yal sys Ych en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\clock x<=clock p/\clock p<=clock en.
Proof.
intros C Top At.
pose proof(YP _ _ C _ _ Top)as Cs.
destruct(Ylti start sys C Top x At)as(p&s&o&ls&rt&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Ent&Run&Ep&Msg&
en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP&PX).
assert(Up:forall q u,reached Yal sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(Yn _ _ _ _ _ _ Top R)).
exists p,msg,o,ls,rt,child,t,en.
split.
2:{ exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Ren(conj Men(conj Gen(conj(YaE _ _ _ _ PX)(YaE _ _ _ _ EP)))))))))). }
destruct Snapshot as(z&Store&Same&Snap).
destruct In as[<-|[<-|[]]].
- left;exists s,z,o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Rp)(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj PX(Up _ _ Rw)))))))))))))))))).
- right.
destruct(Ykzi start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(Ylte _ _ _ _ _ sys e route_callers Cs Re eq_refl(Ykzg start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Ykzn start sys C Top sc Rc)|].
exists s,z,o,ls,rt,child,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Rp)(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj PX(conj(Up _ _ Rc)(conj(ex_intro _ m Mc)(conj Enter Route)))))))))))))))))))).
Qed.
End Qdva.

Module Qdvb.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi QbR QmL QwD QcT6 QcW QAW QYe Q6H Qayz QxJ QcT7 Qct QcQF QcQD QacS QcT8 Qfk Qdn QaY Qa7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM QBA QaA QaL Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbE QQ Qag Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmb Qfc Qe3 Qks Qa8 Qg7 Qb7 Qeh.
Import extra.
Import option.
Import QcN QaK QgH QaG.
Import asm.
Import list.
Import alist.
Import Qxk Qly Q5r Q6m Q8E QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb7 QaL QG Qag.
Import asm.
Import QgH Qak QU QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qjy Qeh Qxk Qcn QgN Qb0N Qak QaK QaG Qg7 Q8E QaL.

Import Qc5 QbE.

Import QaT Qao QbD.


Import Qb7 Qck Qfk.

Import QdQ.


Import Qks QgH.


Import QCW Qbz Q6k.

Import QlR Q8P Q5r QZ Qbp QaA Qaz QaV QN QT QJ Qaf Qah Qbv QU QG Qag QQ Qaa QbC QaY Qa7 Qad Qae Qab Qaj Qbd QaQ QdS Qau QY Qan Qc8 QaM Qav Qb5 Qdw Qdq Qac Qbb Qas Qca QaW Qcl Qbs Qb1 QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj QgK Qx1 QKQ QOf QPd QAI Qdn Qmb QJ7 Q7P Qpx Q6U Qfc Qe3 Qa3 Qar Qi1 QCb Qfa QmI QuJ QrA Qb8 QaNZ Qb0O QrW QZn Qb0T.
Import ffi.


Import QBs.







Import QaV Qbv.

Import Qaa QbC QaY Qad Qae Qaj Qbd QaQ QdS Qau QY.

Import Qav Qb5 Qac Qaz Qbb Qas Qca QaW Qcl QjY QFL.


Import Qc1 QIk Qic Qbs Qb1 QKd QNF.

Import Qah Qa9 QQ Qab Qan Qc8 Qdw Qdq Qev QiB Qcc Qar Qb0V Qb0U.


Import Qax Qao Qck Qb7 QaL QdO Qam QcP QgH Qak QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QN QT QJ Qaf QU Qvg QaP Qdy QbN Qla QG Qlm Qcv Qbu Qb0Y Qb0Z QcC2 QwM QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaL QG Qag.
Import asm.
Import QU Qfa Qc5 QbE Qaf.
Import Parameters.
Import QaT QaY Qa7 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbD Qdn Qfc Qb7.
Import extra.
Import option.
Import list.
Import Qck Qfk.

Import QdQ Qai QY Qmb Qe3 Qks QgH.


Import QCW Qbz Q6k.

Import QlR Qdn Qb0O Q8P Q5r Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaA QcW Qtc QrN Qbv QeJ Qdu Qi1 Qgx QbV Qrr QnS QaT Qbk QG QQ Qau Qaj Qai QU Qav Qae Qac QY QiK Qlz Qf3 Qar Qa8 QaC Qa7 Qaz QeG QN QT Qcc QgE Qic Qad Qb0Y Qdn QaY QQs Qh4 QJ Qaf QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn QcUZ Qab QqR QjH Qju Qaka Qba Qgn Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYW QcT8 Qb0Y QYA Qdva Qa2 QC0 QDz Qel QQO Qckt Qdk QbE Qck Qax QN QJ QdEA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition prep_mark(p:prog 64):bool:=match p with
|If _(DecCall _ _ f[] (Dec _ _ _(Dec _ _ _(panLang.Call(Some(_,Some(_,_)))_ _))))_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Lemma Yltk:YpH prep_mark after_open_site.
Proof. unfold YpH;vm_compute;repeat split;reflexivity. Qed.
Fixpoint leaves(p:prog 64):bool:=match p with
|Raise _ _=>true|panLang.Return _=>true|Seq a b=>leaves a||leaves b|If _ a b=>leaves a&&leaves b|_=>false end.
Lemma Yltl {F} p:leaves p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intro L;try discriminate L;intros s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:A;[discriminate E|].
apply orb_true_iff in L as[L|L];[exact(IHp1 L _ _ A)|exact(IHp2 L _ _ E)].
- apply andb_true_iff in L as(L1&L2).
destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(IHp1 L1 _ _ E)|exact(IHp2 L2 _ _ E)].
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
Qed.
Definition Yltm:=match Yj0 with Seq a _=>a|_=>panLang.Skip end.
Definition Yltn:=match Yj0 with Seq _ b=>b|_=>panLang.Skip end.
Definition Ylto:=match Yltm with If g _ _=>g|_=>Const(n2w 0)end.
Definition Yltp:=match Yltm with If _ a _=>a|_=>panLang.Skip end.
Example handler_shape:Yj0=Seq Yltm Yltn/\Yltm=If Ylto Yltp panLang.Skip/\leaves Yltp=true/\
excludes_site Yitu restore_free Yltm=true.
Proof. split;[reflexivity|split;[reflexivity|split;vm_compute;reflexivity]]. Qed.
Definition Yltq:=match Yltn with Seq a _=>a|_=>panLang.Skip end.
Definition Yltr:=match Yltn with Seq _ b=>b|_=>panLang.Skip end.
Example tail_shape:Yltn=Seq Yltq Yltr/\excludes_site Yitu restore_free Yltr=true/\
(exists a d,Yltq=panLang.Call d(strlit "state_restore")a/\match d with Some(_,Some _)=>False|_=>True end).
Proof. split;[reflexivity|split;[vm_compute;reflexivity|]]. do 2 eexists;split;[reflexivity|exact Logic.I]. Qed.
Lemma Ylts {F}(h w:state 64 F):evaluate(Yltm,h)=(None,w) ->w=h.
Proof.
intro E;destruct handler_shape as(_&S&Lv&_);rewrite S,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval h Ylto)as[[[v]| |]|];try discriminate E.
destruct(negb _)in E;[exfalso;exact(Yltl _ Lv _ _ E)|rewrite evaluate_eqn in E;injection E as<-;reflexivity].
Qed.
Lemma Yltt {F}(h u:state 64 F)q:code h=Yi ->lreach Yj0 h q u ->Yitu q=true ->u=h.
Proof.
intros C R Mk;destruct handler_shape as(S&_&_&Ex);destruct tail_shape as(T&Er& (a&d&Q&Pl)).
rewrite S in R.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)R)as[(-> &_)|[Rl|(w&Ev&_&Rr)]];[discriminate Mk| |].
{ exfalso;pose proof(YaT _ _ Yitv _ _ _ _ C Ex(Yac _ _ _ _ Rl));congruence. }
apply Ylts in Ev;subst w;rewrite T in Rr.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)Rr)as[(-> &_)|[Rl|(w&Ev&Rq&Rx)]];[discriminate Mk| |].
2:{ exfalso;pose proof(YaT _ _ Yitv _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Ev)C)Er(Yac _ _ _ _ Rx));congruence. }
rewrite Q in Rl;destruct(lreach_first _ _ _ _ Rl)as[(_& ->)|(p&x&Edge&_)];[reflexivity|].
exfalso;inversion Edge;subst;exact Pl.
Qed.

Example prep_scope:forallb(YaG(fun _=>false)restore_free)(functions guestAst)=true/\
excludes_site(fun _=>false)restore_free preparation=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition restore_body_mark(p:prog 64):=match p with
|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example restore_origin:List.forallb(YqF restore_body_mark restore_fn)(functions guestAst)=true/\
List.forallb(YaG(YhU restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU restore_body_mark(fun _=>false))(fun _=>true)preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yltu {F}(p x:state 64 F):code p=Yi ->
reached preparation p(Yh guestFn_state_restore)x ->
exists depth finish h exn,reached preparation p YaY depth/\Yy depth=Yy p/\
evaluate(YaY,depth)=(Some(Exception(strlit "EvmErr")exn),finish) /\
reached preparation p Yj0 h/\Yl h=Yl finish/\Yl x=Yl h.
Proof.
intros C R;destruct restore_origin as(D&P0&P1);destruct prep_scope as(Cl&Cr).
destruct(Yf8 _ _ _ D P0 preparation p x _ C P1 eq_refl R eq_refl)
as(q&u&At&_& [Bad|(f&args&ls&rt&Fn&Here&_& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mk:Yitu q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YMG _ _ _ _ _ _ Yitv Cl Cr C At Mk)as Rl.
clear R At Here;rewrite(proj1 prep_shape)in Rl.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)Rl)as[(-> &_)|(w&G&_&Ra)];[discriminate Mk|].
pose proof(branch_run YbA2 Y8l panLang.Skip p w G)as Branch.
destruct(negb _)eqn:Sel;[|destruct(lreach_first _ _ _ _ Ra)as[(-> &_)|(? & ? &Bad&_)];[discriminate Mk|inversion Bad]].
assert(Arm:reached preparation p Y8l p)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
unfold Y8l in Ra.
destruct(tdec _ _ _ _ _ _ _ _ _ _(lr0 _ _)Ra)as[(-> &_)|(b&ls1&rt1&val&mid&En&Ev&Sh&L1&Rb)];[discriminate Mk|].
assert(Mem:Yy mid=Yy p).
{ destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals ls1(dec_clock p))mid _ C Ev). }
pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cm;change(code mid=code p)in Cm.
pose proof(Yn _ _ _ _ _ _ Arm(Yac _ _ _ _ L1))as At1.
unfold YbA5 in Rb.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rb)as[(-> &_)|(v1&_&L2&Rc)];[discriminate Mk|].
pose proof(Yn _ _ _ _ _ _ At1(Yac _ _ _ _ L2))as At2.
unfold YbA4 in Rc.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rc)as[(-> &_)|(v2&_&L3&Rd)];[discriminate Mk|].
pose proof(Yn _ _ _ _ _ _ At2(Yac _ _ _ _ L3))as At3.
clear At1 At2 L1 L2 L3 Rb Rc.
unfold YI9 in Rd,At3.
destruct(lreach_first _ _ _ _ Rd)as[(-> &_)|(q1&h&Edge&Rh)];[discriminate Mk|].
pose proof(reached_child _ _ _ _ _ _ At3(Yvb _ _ _ _ Edge))as Ah.
inversion Edge;subst.
lazymatch goal with En:entry_call _ _ _ ?bd _ _,Ex:evaluate(?bd,_)=(Some(Exception _ ?e),?fin) |- _=>
rename En into Enter;rename Ex into Raised;set(finish:=fin)in*;set(ex:=e)in*end.
pose proof Enter as(vs2&_&Look2&_).
assert(Fn2:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
lazymatch type of Look2 with lookup_code(code ?st)_ _=_=>
assert(C3:code st=Yi)by exact(eq_trans Cm C);
pose proof(Yai st _ _ _ _ _ _ _ _ C3 Fn2 Look2)as Eb end.
subst.
lazymatch type of Rh with lreach _ ?hh _ _=>
assert(Ch:code hh=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Raised)C3)end.
pose proof(Yltt _ _ _ Ch Rh Mk)as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _ At3 ltac:(split;reflexivity)Enter)as Ad.
do 3 eexists;exists ex;split;[exact Ad|split;[exact Mem|split;[exact Raised|split;[exact Ah|split;reflexivity]]]].
Qed.

Section Opening.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yi) (Top:reached QG.entry_call start Yal sys).
Theorem Yltv(p:state 64 F):
reached Yal sys preparation p ->
exists o ls rt child t msg,reached Yal sys Yax p/\reached Yax p preparation p/\
reached Yal sys root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
exists en site w lw,reached Yal sys Ych en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\
List.In site[Ye1;YqY(strlit "process_message")] /\reached Yal sys site w/\
Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ych en/\reached Ych en Yax p.
Proof.
intros At;pose proof(Yltf start sys C0 Top)as C.
assert(Rp:reached Yal sys YPG p).
{ destruct(Ykzh start sys C0 Top prep_mark after_open_site p preparation Yltk At eq_refl eq_refl)as(u&Ru&Edge).
assert(E1:u=p).
{ unfold after_open_site in Edge;inversion Edge;subst;try reflexivity.
all:exfalso;lazymatch goal with Eb:prepared=preparation|- _=>pose proof(f_equal prep_mark Eb)as Bad;vm_compute in Bad;discriminate Bad end. }
subst u.
destruct(Ykzh start sys C0 Top YbN7 YPG p after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)as(v&Rv&Next).
assert(E2:p=v).
{ inversion Next as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst v;exact Rv. }
assert(PP:reached Yax p preparation p).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(Ct:YPG=Yax)by(rewrite(proj1 child_tail_shapes);reflexivity).
destruct(Ykzh start sys C0 Top YbN8 root_open p YPG(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)
as(o&Ro&Edge).
assert(OP:reached root_open o Yax p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeeh o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN8 YPG=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(Ye9 v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yfs,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>
rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(Ylth start sys C0 Top o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(Ylte _ _ _ _ _ sys en process_callers C Ren eq_refl(Ykzg start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact PP|]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(Yn _ _ _ _ _ _ EO OP))))))))).
Qed.

End Opening.
Definition Yltw(start p:state 64 HostMemory.HostMemory)msg:=exists o ls rt child t w lw,
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt/\
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yy o=Yy(set_locals lw(dec_clock w)) /\
reached Ye1 w Ych(set_locals lw(dec_clock w)) /\
reached Ych(set_locals lw(dec_clock w))Yax p/\
reached QG.entry_call start Ye1 w.
Theorem Yltx(start sys p:state 64 HostMemory.HostMemory):
code start=Yi ->reached QG.entry_call start Yal sys ->reached Yal sys preparation p ->
reached QG.entry_call start Yax p/\reached Yax p preparation p/\
exists msg,Yltw start p msg \/exists child,Yjwz start p msg child.
Proof.
intros C Top At.
pose proof(YP _ _ C _ _ Top)as Cs.
destruct(Yltv start sys C Top p At)as(o&ls&rt&child&t&msg&Rp&PP&Ro&Ent&Run&Ep&Msg&
en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP).
assert(Up:forall q u,reached Yal sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(Yn _ _ _ _ _ _ Top R)).
split;[exact(Up _ _ Rp)|split;[exact PP|exists msg]].
destruct In as[<-|[<-|[]]].
- left;exists o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(Up _ _ Rw))))))))))).
- right;exists child.
destruct(Ykzi start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(Ylte _ _ _ _ _ sys e route_callers Cs Re eq_refl(Ykzg start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Ykzn start sys C Top sc Rc)|].
exists o,ls,rt,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj(Up _ _ Rc)(conj Enter Route)))))))))))).
Qed.
End Qdvb.

Module Qdvc.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a.
Definition fee_rate:N:=90000000000000.
Definition pair_plan:=QdZy.take_cost trial_text(YHA,YJc) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdZy.cost_good F trial_text(trial_text_ok F)).
split;[exact YUa|exact YVO].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YHA YJc 400(before_mark charge_cut blue_pair) [].
Import Qda6 QdZw.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@QbW.Ycm F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YHA YJc 400(before_mark charge_cut blue_pair) []2329 s YUa YVO front_ok M(knows_none F s)r t k).
Qed.
Import Qpb QdOF.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yfx fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YUa|exact YVO]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(YlC1 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yfx fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qpb.at_seq _ _ _ _ _ _ _ _).
+exact(YlC1 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok
(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End Qdvc.

Module Qdvd.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdvc QdZx QdaB QdZw QkL QhI QdaA.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->
Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTF in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>
pose proof(YWf entry(Yfn(strlit "ev")64)_ v(Ydx entry _ ev 64 V)Loaded)as DM;
pose proof(YeI entry ev 64 gas V DM G)as Gas;
destruct(Y2w entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)
end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->
globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWf s(Yfn(strlit "ev")112)_ v(Ydx s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybd st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb54 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdaB.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Y0q _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yy in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YR6 _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yy in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YeO x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdvd.

Module Qdve.
Import Qab.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a Qdvd Qdvc QdZw Qc7 QaE.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.

Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yfx fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3Q _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YIf fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaN YI charge_tail u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YR6 _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qgk.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End Qdve.

Module Qdvf.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import Qdve QdZx Qdvc Qda3.

Definition lean_rate:N:=90000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Ydo Yie)sharp_rows.
Definition curves:rows_fun:=known YHA YJc.
Definition digits:rows_fun:=least base_rows(known(fst YlIp) (snd YlIp)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YlC1 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n) ->YdY lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdY lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydu:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfN(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfN(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfN(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlJJ)(snd YlJJ)).
Lemma check_p256:YfN(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfN(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.


Lemma new_computed:YfN(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylj root start Yie Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YHA YJc YUa YVO)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YlIp).
{ exact(YlIq F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=Qdak.YlK4 root start/\ forall s,reached root start blue_pair s->mapped s->QdZw.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(YdY lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygh _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygh _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygh _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(Ygh _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlJK F))(proj2(YlJK F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QXQ.YME Qdai.fee_rate lean_rate s(Qdac.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Qdaj.YlK3 true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QXQ.YME Qdai.fee_rate lean_rate s(Qdac.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Qdaj.YlK3 false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygh _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdY lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb7 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb7 lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (Ygh _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qdvf.

Module Qdvg.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QAG QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg Qdvf QdZw Qda6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcD QdcE QdcK QdcL.

Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yi guestAst source_work.
 
Local Abbreviation top:=(0,2^64-1).
Definition wide_args:list rng:=[top;top;top;(0,1024);top].
Definition min_state:state2:=List.fold_left(take trial_text) [Row 10 "min" [(32,32);top]] (Qa5U.YKN,[]).
Definition modexp_rows(T:rows_fun):rows_fun:=fun f args=>if andb(YgZ f(strlit "buffer_read")) (fits args wide_args)then Some(wide_read,top)
else if YgZ f(strlit "min")then known(fst min_state) (snd min_state)f args else T f args.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Print modexp_short.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Lemma wide_size {F} (s:state 64 F)vs ps body sh:FLOOKUP Yi(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->
List.Forall2 ranged wide_args vs ->body=Yh guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=1024.
Proof.
intros D Loc Sh Rg;rewrite YlNm in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_buffer_read=body)as E2.
rewrite<-E1 in Loc,Sh;split;[exact(eq_sym E2)|clear D E1 E2].
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|v0[|v1[|v2[|v3[|v4[|v5 vs]]]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? _ R3];inversion_clear R3 as[|? ? ? ? R4 _].
assert(W:exists sz,v3=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 3 l panLang.One)Sh)as Q;cbn in Q;destruct v3 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);exists sz;split;[|destruct R4 as(_&R4);exact R4].
unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Local Opaque trace digits known fits.
Lemma modexp_rows_hold {F} root(start:state 64 F)T:holds root start T ->holds root start(modexp_rows T).
Proof.
intros Th f args out Q;unfold modexp_rows in Q.
destruct(andb _ _)eqn:Hit.
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(Ykdx _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(wide_size s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(YlN5 s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- clear Hit;destruct(YgZ f(strlit "min"));[|exact(Th f args out Q)].
refine(fine_rows root start(known(fst min_state) (snd min_state))_ f args out Q).
assert(G:good F min_state).
{ unfold min_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarT F)|constructor]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Theorem modexp_short_holds:YdY lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(YlO1 lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdvg.

Module Qdvh.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QAG QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg Qdvf QdZw Qda6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcL.

Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yi guestAst source_work.
 
Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yh guestFn_pre_blake2f).
Definition blake_short:N:=Eval vm_compute in match blake_quote with Some n=>n|None=>0 end.
Print blake_short.
Lemma blake_checked:blake_quote=Some blake_short.
Proof. vm_cast_no_check(eq_refl(Some blake_short)). Qed.
Lemma decl_blake:FLOOKUP Yi(strlit "pre_blake2f")=Some([],(Yh guestFn_pre_blake2f,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque trace base_rows.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Theorem blake_short_holds:YdY lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(YlO1 lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdvh.

Module Qdvi.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QAG QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg Qdvf QdZw Qda6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.
Import Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qa6h Qa6q Qa6r QU QXu QhI QkL QNi QdMD QxA QdcD QdcL Qdvg Qdvh.

Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi source_work.
 
Local Abbreviation few_check_price:=QdcP.YlOC.
Local Abbreviation few_check_work:=QdcP.YlOG.
Definition zero_row:row:=(strlit "memzero",([(0,2^64-1);(0,32)],(36+65*(32/8+7),(0,2^64-1)))).
Lemma zero_row_fine F:row_fine F zero_row.
Proof.
intros ps body sh D s vs M Loc Sh Rg;unfold zero_row in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite YlMj in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_memzero=body)as E2.
rewrite<-E1 in Loc,Sh;rewrite<-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);destruct R2 as(_&Le);cbn[snd]in Le.
intros r t k E Nt W;split;[|intros v _;apply top_all].
refine(N.le_trans _ _ _(YkPd s sz M _ _ r t k E Nt W) (short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.
Definition post_quote:=option_map rc(body_price YCP[zero_row]100 YR9[]).
Definition tight_post:N:=Eval vm_compute in match post_quote with Some n=>n|None=>0 end.
Print tight_post.
Lemma post_checked:match body_price YCP[zero_row]100 YR9[]with Some o=>rc o=?tight_post|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Import Qda5.
Local Opaque Y0Y YlJd body_price price YCP YaX.
Lemma tight_post_work {F}:@Ycm F YI YR9 tight_post.
Proof. intros s r t k M;exact(body_from_known YCP[zero_row]100 YR9[]tight_post s(@YaX6 F) (List.Forall_cons _(zero_row_fine F) (List.Forall_nil _))post_checked M(knows_none F s)r t k). Qed.
Definition tight_wrapper_price:N:=YXR+YI YAy+few_check_price+tight_post.
Eval vm_compute in tight_wrapper_price.
Theorem tight_wrapper_work {F} root(start s:state 64 F):
reached root start YnT s ->mapped s ->
YlIv s ->
YbL s YnT tight_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YI YAy+(few_check_price+tight_post)).
assert(Suffix:forall u,caller_path Yb4F YAy u YnT s ->mapped u ->YbL u YAy suffix).
{ intros u Path Mu.
pose proof(YR6 _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(YbL u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3y YR9)
(YI YAy+(few_check_price+tight_post))).
apply(Yb59 _ _ _ _ _ few_check_price tight_post _ Mu).
- intros body ls rt Entry.
destruct(YlIt _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact tight_post_work. }
pose proof(Yb3d _ _ _ _ YXR suffix s r t k checker_cut
(@Ye6 F _ YaX6 _ _ prefix_price)
ltac:(unfold suffix,YXR,few_check_price;lia)Suffix M E NT W).
unfold tight_wrapper_price,suffix in*;lia.
Qed.
Theorem tight_pairs_work {F} root(start s:state 64 F):reached root start YnT s ->mapped s ->QdZw.frame_values s ->YbL s YnT tight_wrapper_price.
Proof. intros R M V;exact(tight_wrapper_work root start s R M(QdZw.YlJ1 s M V)). Qed.
 
Theorem tight_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start YnT s ->mapped s ->QdZw.frame_values s) ->
YdY lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],tight_wrapper_price)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(tight_pairs_work root start s Re M(V s Re M))).
Qed.
End Qdvi.

Module Qdvj.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
Import Lia.
Import Ast HostMemory.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QG Qaf Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qaw QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu Qdx QcY Qby Qf2 QbE QbH QfC Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW QaT QdL7 QdLm QdLn QdLl QdMi QdN7 Q4v QvA QdMh Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QUS QdNX Q1N QdRG QdSE Qa1 QU QT QbS Qc9 QQ QN Qc2 Qc7 QaE QJ Qaa QEM QkJ QeS Qae Qg1 QaP QbK QAQ Qah QsD Qgk Qfp Qld QdN8 QaS QmV Qav Qdo Qcs Qat.

Import QdcR QdSF QsZ QYA Qdan Qdao QdZw Qb7 QaL Qfc QbE Qa6i Qdk QN Qdvb.

Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u ->
(q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
 
Definition start_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f[]) (Seq(panLang.Call _ _ _)_)=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition Ylty(p:prog 64):bool:=if prep_mark p then true else start_mark p.
Lemma Yltz:YeZ prep_mark QG.entry_call=[preparation] /\YeZ start_mark QG.entry_call=[Ycg] /\
prep_mark Ycg=false/\prep_mark preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ylu0 c l p:=exit_price(YMs[]c)c(Ycq l)p.
Fixpoint way_rows c(l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match Ylu0 c l p with Some n=>way_rows c((f,n)::l)fs|None=>None end|None=>None end end.
Definition undo_row:mlstring*N:=(strlit "state_restore",QWu.YLU).
Definition pair_row:mlstring*N:=(strlit "pre_alt_bn128_pairing_check",Qdvi.tight_wrapper_price).
Definition Ylu1:=List.map strlit["run_precompile";"frame_prologue";"frame_start"].
 
Definition Ylu2(l:list(mlstring*N)):=List.filter(fun a=>negb(bool_decide(fst a=strlit "state_restore")))l.
Definition prep_quote base seed:=Ylu0(Yja(undo_row::base)) (Ylu2 seed)preparation.
Lemma Ylu3 g m l f:Ycq((g,m)::l)f=if bool_decide(g=f)then Some m else Ycq l f.
Proof. unfold Ycq;cbn[List.find fst];destruct(bool_decide(g=f));reflexivity. Qed.
Lemma Ylu4 g m l:Ylu2((g,m)::l)=if bool_decide(g=strlit "state_restore")then Ylu2 l else(g,m)::Ylu2 l.
Proof. unfold Ylu2;cbn[List.filter fst];destruct(bool_decide(g=strlit "state_restore"));reflexivity. Qed.
Lemma Ylu5 l f n:Ycq(Ylu2 l)f=Some n ->Ycq l f=Some n.
Proof.
induction l as[|[g m]l IH];[trivial|].
rewrite Ylu4,Ylu3;destruct(bool_decide(g=strlit "state_restore"))eqn:G.
- intro Q;destruct(bool_decide(g=f))eqn:H;[exfalso|exact(IH Q)].
apply bool_decide_spec in H,G;subst f g;clear IH;induction l as[|[g m0]l IH];[discriminate Q|].
rewrite Ylu4 in Q;destruct(bool_decide(g=strlit "state_restore"))eqn:G;[exact(IH Q)|].
rewrite Ylu3,G in Q;exact(IH Q).
- rewrite Ylu3;destruct(bool_decide(g=f));[trivial|exact IH].
Qed.
Definition Ylu6 base seed:=match way_rows(Yja(pair_row::base))seed Ylu1 with Some l=>Ylu0(Yja(pair_row::base))l start_call|None=>None end.
Definition Ylu7 base seed:=plus(Some 1) (plus(Ylu6 base seed) (Ylu0(Yja base)seed Yu8)).


Definition Ylu8 a b base seed:=Qdv4.deep_quote Ylty(fun p=>if prep_mark p then a else b) (YMs[] (Yja base)) (Yja base) (Ycq seed)400%nat Ych.

Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YMs Ycq Yja.
Theorem Ylu9 root(start:state 64 F)c names:YiY root start c ->forall l m,Yeh C root start(Ycq l) ->
way_rows c l names=Some m ->Yeh C root start(Ycq m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[way_rows]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(Ylu0 c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHV C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlOf _ c(Ycq l)C root start(YWi root start[]c E(List.Forall_nil _))E R p n W).
Qed.
Lemma YluA root(start:state 64 F)c l p n:YiY root start c ->Yeh C root start(Ycq l) ->Ylu0 c l p=Some n ->Yb7 C root start p n.
Proof. intros E R W;exact(YlOf _ c(Ycq l)C root start(YWi root start[]c E(List.Forall_nil _))E R p n W). Qed.
Lemma YluB root(start:state 64 F)q z r:reached root start q z ->Yeh C root start r ->Yeh C q z r.
Proof. intros At R f ps p sh n D Q;exact(YlA _ _ _ _ _ _ _ At(R f ps p sh n D Q)). Qed.
Lemma YluC root(start:state 64 F)q z base:reached root start q z ->List.Forall(YbV root start)base ->List.Forall(YbV q z)base.
Proof. intros At G;refine(List.Forall_impl _ _ G);intros a;exact(Yknw _ _ _ _ At a). Qed.
Lemma YluD(s:state 64 F)p q a b:mapped s ->has_heap s ->Yfx C s p a ->
(forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->Yfx C u q b) ->Yfx C s(Seq p q) (1+(a+b)).
Proof.
intros M H P Q.
intros r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:El;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ El Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ El ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(YQ _ _ _ _ El M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma launch_pairs(s:state 64 F):panSem.code s=Yi ->
(forall en,reached Ycg s(Yh guestFn_frame_start)en ->Yl en=Yl s ->pairs_ok(Yh guestFn_frame_start)en) ->
forall u,reached start_call s YnT u ->frame_values u.
Proof.
intros C0 All u R.
destruct(reached_first_step _ _ _ _ R)as[(Bad&_)|(p1&s1&Edge&Rest)];[discriminate Bad|].
assert(Path:reached Ycg s p1 s1)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge]).
unfold start_call in Edge;inversion Edge;subst.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&_&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C0 Fn Look)as ->.
exact(All _ Path eq_refl u Rest).
Qed.
Theorem YluE base seed a b n root(x:state 64 F):panSem.code x=Yi ->
(forall p u q,reached root x q u ->List.In q(YeZ p QG.entry_call) \/p q=false) ->
List.Forall(YbV root x)base ->Yeh C root x(Ycq seed) ->
(forall p,reached root x preparation p ->Yb2 preparation p(Yh guestFn_state_restore)QWu.YLU) ->
(forall s en,reached root x Ycg s ->reached Ycg s(Yh guestFn_frame_start)en ->Yl en=Yl s ->
pairs_ok(Yh guestFn_frame_start)en) ->
prep_quote base seed=Some a ->Ylu7 base seed=Some b ->Ylu8 a b base seed=Some n ->
Yb7 C root x Ych n.
Proof.
intros C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YHM root x base G)as E.
refine(Qdv4.deep_quote_ok Ylty _ _ _(Ycq seed)400%nat C root x(YWi root x[] (Yja base)E(List.Forall_nil _))E R _ Ych n Q).
intros p Mk s Rs Ms Hs;destruct Yltz as(S1&S2&N1&Y1);unfold Ylty in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(YbV preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(YluC _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(YluA preparation s _(Ylu2 seed)preparation a(YHM _ _ _ Gs) (fun f ps p sh n D Q=>YluB _ _ _ _ _ Rs R f ps p sh n D(Ylu5 seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
unfold Ylu7 in Qb;apply YiR in Qb as(one&rest& [= <-] &Qb& ->);apply YiR in Qb as(f&d&Qf&Qd& ->).
change Ycg with(Seq start_call Yu8).
refine(YluD s start_call Yu8 f d Ms Hs _ _).
+assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(Gs:List.Forall(YbV start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(YluC _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(Qdvi.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs(fun en=>Pairs s en Rs)u Hu)r t k). }
pose proof(YHM _ _ _ Gs)as Es.
unfold Ylu6 in Qf;destruct(way_rows _ seed Ylu1)as[l|]eqn:Ql;[|discriminate Qf].
pose proof(Ylu9 start_call s _ Ylu1 Es seed l(YluB _ _ _ _ _ As R)Ql)as Rl.
exact(YluA start_call s _ l start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x Yu8 u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YluA root x _ seed Yu8 d E R Qd u Au Mu Hu).
Qed.
End Row.
End Qdvj.

Module Qdvk.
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
Import Qat QJ Qfp Qld QdN8 QLC.
Open Scope N_scope.
Section Prefix.
Variable fuel:nat.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint stop_at(d:nat) (p:prog 64):prog 64:=match d with
|O=>p
|S i=>match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>stop_at i q|_=>p end end.
Fixpoint prefix_quote(d:nat) (p:prog 64):option N:=match d with
|O=>Some charge
|S i=>match p with
|Seq a b=>plus(Some 1) (plus(row_quote plain prices rate fuel a) (prefix_quote i b))
|Dec _ _ _ b=>plus(Some(YI p)) (prefix_quote i b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YkgT prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (prefix_quote i b))
|_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YUU:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis prices_ok:YiY root start prices.
Hypothesis rate_ok:Yeh C root start rate.
Theorem prefix_ok d:forall p n,prefix_quote d p=Some n ->
Yb7 C root start(stop_at d p)charge ->Yb7 C root start p n.
Proof.
induction d as[|i IH];intros p n Q Tail.
{ injection Q as<-;exact Tail. }
destruct p;cbn[prefix_quote]in Q;try discriminate Q.
- apply YiR in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q Tail)).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
exact(paid_seq C _ _ _ _ _ _(row_quote_ok plain prices rate C root start YUU prices_ok rate_ok fuel _ _ Qa) (IH _ _ Qb Tail)).
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgS C _ _ _ _ _ _ _ _ _(Y2v C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb Tail)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QLC.YkiX C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb Tail));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Prefix.
End Qdvk.

Module Qdvl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QF7 QaE Qat Qag Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I Qch Qao Qbl QcH Qdq Qb0 Qrm Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QRF Qb1 Qar Qez Qbo Qaw Q22 Qc5 QJQ Qdi QbH QmA Qky QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qc6 Qdp Qjn QZ QZl Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qol QT QU Qcc Qan Qvb QmK Qre Qai Qc1 Qwh QeW QdS QjY Qad Qay QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P QL4 QhV QI5 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import QdWO Qdms.
Theorem delta_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yk0Y start lower ->
forall sys(z:S),reached QG.entry_call start Yal sys ->reached Yal sys Yb3 z ->lower+1<=clock z ->outer_delta sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(Yksm sys z(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YEH input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdV start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YRO start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj61 start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQN out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)
as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(YlCp out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&Dir& (owns&Tabs&Cover) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YjQN out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected
(YjQM out sys inc b bs pl rows n bo arr Frame Work)). }
exact(delta_from_directory sys z1 bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir).
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem transaction_delta:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yal sys ->reached Yal sys Yb3 z ->outer_delta sys z).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 1 _ Yc3)(Yqv 1 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+1)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YkZN input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(delta_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Yhw 1 sys) (Yhw 1 z)
(Yos 1 _ _ _ _ Root) (Yos 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
End Facts.
End Qdvl.

Module Qdvm.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbl QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 QaB QaV QJQ Qn1 Qc1 Qa7 QaN Qdi Qam QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
Import finite_map alist.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qlz Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdOG QdM3 Q7B QOA Qio Qa5 Qad Qdj QaH Qdz QsT Qfi QdOH QBx Q9D QdOI Qgk QeS.
Import Basic Ast HostMemory.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 QdLt Q9D QOA QXQ QaG QaH Qae QdOP QaS QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ Qas9 QnM QdOG QdOM QdOI Qee Qdms QdOQ Qfp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152/\
room b+160+128*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(Yhw c sys)(Yhw c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yo sys h ->w2n h<=w2n tx) ->YbY b tx ->
Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAU _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan b tx 16(Yx r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(YksN b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yx r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Width Rr Cc)as End.
unfold room,Ysq,Yo in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yz)eqn:Hi;
lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yk0Y start lower ->
forall sys inc(b:S),reached QG.entry_call start Yal sys ->reached Yal sys Ybo inc ->
reached Ybo inc YbN b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YRO start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YjQN out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected
(YjQM out sys inc b bs pl rows n bo arr Frame Work))
as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&
_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yal sys ->reached Yal sys Ybo inc ->
reached Ybo inc YbN b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 1 _ Yc3)(Yqv 1 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+1)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(YkZN input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(Yhw 1 sys)(Yhw 1 inc)(Yhw 1 b)
(Yos 1 _ _ _ _ Root) (Yos 1 _ _ _ _ Route) (Yos 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End Qdvm.

Module Qdvn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import QBr QxH QcV QBB QAq QCf QuO Qa5j Qas8 Qa5f Qa5h QaN Qdj QaH QaG Qa5b QhV QI5 QWk Qas9 Qaxu QWW Qfp Qab QdOF QdOI QdOJ QdOL Qco QbO QdOM.
Import HostMemory.
Import Qij QeM QeO Qlh Qoq QE1 Qyv Qfm QiJ QsZ.

Import Qac QeM QeO Qfm QE6 Qam Qaf QdOO QdOP QdOQ QdOR Qdvl QJ0 Qgk QdWz Qdbt QdeH QdeI QdeN QdeM QXQ QduP Qdvm Qdv6 Qdn4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Opaque YdC Yb3 source_work.
Import Qdmp Qdmr Qdn5 Qdn1 QdZW.
Definition low_builder:N:=Eval vm_compute in counted_price 0 Ylge.
Definition low_both:N:=Eval vm_compute in Qdn4.low_scan_byte+(YI account_loop+scan_fee)/128+1.
Eval vm_compute in(low_builder,low_both,Qdn4.low_scan_byte).
Lemma low_counted m d:128*m<=d ->counted_price m(Ylge+Qdn4.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YI account_loop+scan_fee<=(low_both-Qdn4.low_scan_byte)*128)by(vm_compute;discriminate).
assert(V:Qdn4.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 Ylge);unfold counted_price.
revert U V;generalize(YI account_loop+scan_fee)low_both Qdn4.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis NormalTx:Ylgc.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys YpV z ->room sys<=room z+d) ->
(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 account_rate Yal sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _(transaction_taken Yc3 YfK)
(YaA _ _(YktV Yc3 YfK)(YaA _ _(transaction_delta Yc3 YfK) (YaA _ _ economical_rate NormalTx)))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yal sys YpV s)in At;change(Yfx account_rate s YpV(low_builder+low_both*d)).
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YktS sys s(YP _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yl b))in Took;rewrite<-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yl b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yl b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Yks8 account_rate s YpV _ _(Qdn5.builder_counted s(Ylge+Qdn4.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low account_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YME QdZW.witness_rate account_rate x _ _ _ _ Mx Hx _);[vm_compute;first[discriminate|reflexivity]|exact scan_floor|].
exact(YlA _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(YlgN _ _ _ _ 8000000000000 13710000000000 account_rate scan_floor ltac:(vm_compute;discriminate) (Normal sys z Root Z)x r y w Rx Mx Hx E Nm W).
Qed.
 
Theorem low_heap_at rate:account_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
forall d,(forall z,reached Yal sys YpV z ->room sys<=room z+d) ->
(forall z,reached Yal sys Yb3 z ->room sys<=room z+d) ->
Yb7 rate Yal sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(YbZ _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YME account_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.






Check low_heap_at.
End Qdvn.

Module Qdvo.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qfp QLC.
Section Bind.
Context {F:Type} (C:N).
Lemma YluF root(start:state 64 F)key sh f args q a b d:
(forall s body ls rt v z,reached root start(DecCall key sh f args q)s ->mapped s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) ->
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb2 root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Yb7 C root start q b ->
Yb7 C root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YhK _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb2 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaN YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End Qdvo.

Module Qdvp.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhu QaN QcG Qdx QcY Ql3 QdMf.
Definition warm_site(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")
|_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site[] (Yde false)with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.



Lemma YluG {F} mark p target:prefix_target mark[]p=Some target ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u/\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as<-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YL3(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+exact(IHp2 Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail).
Qed.
End Qdvp.

Module Qdvq.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhu QaN QcG Qdx QcY Ql3 QdMf Qdvp Qiq Qft.
Definition hot(p:prog 64):=match p with
|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new")
|_=>false end.
Lemma hot_tables:forallb(YaG hot YlV)(functions guestAst)=true/\
forallb(YaG hot Yje)(functions guestAst)=true/\
excludes_site hot Yje YfX=true/\
forallb(YaG hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start 0.
Hypothesis P:YC QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:
YjS[]p=true ->YhI p=true ->excludes_site YlQ Yl2 p=true ->
prefix_target hot[]p=Some q ->hot q=true ->
reached QG.entry_call start p s ->heap_at s h ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YluG _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YP _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaJ low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdM p s low 0).
{ apply(YbdP p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdI p s lower(Yks low)C(YZL p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
pose proof(YbdI p s 0(Yks low)C(YZL p s low C NoInit 0 Saved)
hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaJ low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:Y8 u).
{ refine(YkR hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yo u ptr)in Ptr.
assert(hp=ptr)by(unfold Yo in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
End Qdvq.

Module Qdvr.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhu QaN QcG Qdx QcY Ql3 QdMf.

Definition binding k n half q:=DecCall k One(strlit "htab_new")(YGv n half)q.
Lemma YluH {F} root(start s t:state 64 F)k n stride half q ret h:
YbnJ n stride half=true ->mapped s ->heap_at s h ->
reached root start(binding k n half q)s ->
evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+Yau stride half<=w2n ptr/\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in*.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
cbn[YGv extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkgX in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkgW en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qdvr.

Module Qdvs.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhu QaN QcG Qdx QcY Ql3 QdMf Qdvp Qiq Qft Qdvq Qdvr Qgk Qfp.
Definition YluI {F} root(start:state 64 F):=forall p s,hot p=true ->reached root start p s ->Y8 s.
Lemma YluJ {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->
YC QG.entry_call start 0 ->
YluI QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct hot_tables as(A1&A2&A3&A4).
refine(YkR hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma YluK {F} root(start:state 64 F)k sh n stride half q:
YluI root start ->
hot(DecCall k sh(strlit "htab_new")(YGv n half)q)=true ->
YbnJ n stride half=true ->
forall s body ls rt v z,reached root start(DecCall k sh(strlit "htab_new")(YGv n half)q)s ->
mapped s ->QJ.entry_call s(strlit "htab_new")(YGv n half)body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+Yau stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms(vs&A&L&_)New.
destruct(Sites _ _ Target R)as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[YGv extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkgX in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkgW en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
rewrite(YDg z h1(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(YDg s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qdvs.

Module Qdvt.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSF QdWv.

Import QdWw QdX3 QdX2 QLC QdX4 Qdvo Qdvs Qdvq QdMf QbQ.
Definition YWD(args:list(exp 64)) (n h:N):bool:=
match args with
|panLang.Const x::panLang.Const y::nil=>N.eqb(w2n x)n&&N.eqb(w2n y) (2*h)
|_=>false end.
Lemma YluL args n h:YWD args n h=true ->args=YGv n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[YWD];rewrite Bool.andb_true_iff,!N.eqb_eq;intros[A B].
unfold YGv;rewrite<-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition YluM k sh f args(q:prog 64):option N:=
if hot(DecCall k sh f args q)then
if YWD args 20 32 then Some 4248 else
if YWD args 52 8 then Some 1720 else None
else None.
Lemma YluN {F} C root(start:state 64 F)k sh f args q a b d:
YluI root start ->YluM k sh f args q=Some d ->
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb2 root start body a) ->
floor_ok(DecCall k sh f args panLang.Skip)=true ->
Yb7 C root start q b ->
Yb7 C root start(DecCall k sh f args q) (YI(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply YluF;unfold YluM in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new")by(unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(YWD _ _ _)eqn:A in G.
- injection G as<-;apply YluL in A;subst args.
exact(YluK _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(YWD _ _ _)eqn:D in G;[|discriminate].
injection G as<-;apply YluL in D;subst args.
exact(YluK _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End Qdvt.

Module Qdvu.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSF QdWv.

Import QdWw QdX3 QdX2 QLC QdX4 Qdvt Qdvs.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(YI p))(surcharge b)
|DecCall key sh f args b=>match YluM key sh f args b with
|Some d=>plus(Some(YI p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b)))
|None=>plus(Some(YI p))(plus(match YkgT prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end
|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YI p+flat)else None
|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:YluI root start.
Hypothesis YUU:forall p n,plain p=Some n ->Yb7 C root start p n.
Hypothesis prices_ok:YiY root start prices.
Hypothesis rate_ok:Yeh C root start rate.
Hypothesis body_ok:Yb7 C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Yb7 C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply YiR in Q as(x&y& [= <-] &Q& ->).
eapply YkgP;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply YkgP;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(YUU _ _ Qb))|lia].
+eapply YkgP;[exact(paid_seq C _ _ _ _ _ _(YUU _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply YkgP;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- lazymatch type of Q with context[YluM ?key ?sh ?f ?args ?tail]=>destruct(YluM key sh f args tail)as[d|]eqn:Size end.
{ apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as<-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply YkgP;[refine(YluN C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply YiR in Q as(x&y& [= <-] &Q& ->);apply YiR in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgS C _ _ _ _ _ _ _ _ _(Y2v C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QLC.YkiX C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qdvu.

Module Qdvv.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9.

Import QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qfp QdMf.
Local Opaque evaluate Yi.
Lemma fresh_room {F}(s mid:state 64 F):
mapped s ->Y8 s ->evaluate(Qc1.fresh_tx_call,s)=(None,mid) ->
room mid+row_bytes<=room s.
Proof.
intros M(h&fp&sp&Ptr&O)New.
destruct(Yc1 s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),Ykgf in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ykgg en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgV fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }

rewrite(YDg mid h1(proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(YDg s h(proj1 Ptr)ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.

Lemma YluO {F} C root(start:state 64 F)p q a b flat:
Yb7 C root start p a ->Yb7 0 root start p flat ->
Yb7 C root start q b ->
forall s,reached root start(Seq p q)s ->mapped s ->has_heap s ->
(forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->
Yfx C s(Seq p q) (1+N.max a(flat+b-C*row_bytes)).
Proof.

intros P Flat Q s Re M H Grow r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(YaN YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
pose proof(proj1(Flat s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H None u j L ltac:(discriminate)J))as Cost.
pose proof(N.mul_le_mono_l _ _ C(Grow u eq_refl))as Space;rewrite N.mul_add_distr_l in Space.
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End Qdvv.

Module Qdvw.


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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6 QdNW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QduI Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS QUS QdNX Q1N QdRG QdSE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSF QdWu.

Import QdWw QdX1 QdX0 QLC QdX4 QdX5 Qgk QdOR QXQ QsZ.

Import QdX6 QdXG QdXH QBx Qdmg QdXK QY4 QdSM Q4f QdXN QdXO QBZ QCP QNI QdXP QdmG QduJ Qde7 QdvD.

Import QdcR QduK QduO QdeM QduP.
Theorem tx_frame_seed:YjF YGy YFf ->YL7 ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start Yal sys ->Yb7 Ywm Yal sys(Yh guestFn_run_frames)joint_frames_total) /\
Yb7 Ywm QG.entry_call start(Yh guestFn_set_delegation)QdvS.YltO).
Proof.
intros A C;refine(YbZ _ _ _(YaA _ _(joint_frames_hold Qddx.YlS2 A C)(QdvS.YltQ(Yklw(YklK(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R&D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(YME QdvD.auth_byte Ywm y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QduW Qduq Qdus Qdut Qdmh QdWg Qdmi QdvY Qduy Qdv1.
 
Definition way_price loops c l p:=exit_price(YMs loops c)c(Ycq l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YMs Ycq.
Theorem way_table_ok loops c names:YiY root start c ->Y9N root start loops ->forall l m,Yeh C root start(Ycq l) ->
way_table loops c l names=Some m ->Yeh C root start(Ycq m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHV C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlOf _ c(Ycq l)C root start(YWi root start loops c E L)E R p n W).
Qed.
End Table.

Definition sign_tx:list(mlstring*N):=((strlit "state_restore",QdYI.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Ykms)::YlsO).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QdvS.YltO)]).
Import QcI Qdv4 QdvZ.

Definition tail_tx:=(strlit "state_restore",QWu.YLU)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yja tail_tx) []Yjk with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yja tail_tx) []Yjk=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import Qdvb Qdvj Qdan QdZw Qdk Qb7 Qfc.
Definition early_rows:=Eval vm_compute in match way_table[] (Yja sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (Yja sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match Ylu7 sign_tx early_rows with Some n=>n|None=>0 end.
Lemma launch_checked:Ylu7 sign_tx early_rows=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match Ylu8 prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:Ylu8 prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.

Lemma tail_position:Qdvk.stop_at 6%nat creation_body=Yjk.
Proof. reflexivity. Qed.
Definition creation_quote:=Qdvk.prefix_quote 10%nat tail_fee(YMs[] (Yja sign_tx)) (Yja sign_tx) (Ycq depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yja sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yja sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import Qdv3 Qdv4.
Definition live_mark(p:prog 64):=if warm_mark p then true else if YkYU p then true else YkYn p.
Definition live_fee(p:prog 64):=if warm_mark p then Qduq.warm_price
else if YkYU p then Qduq.slots_price
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YMs tx_loops(Yja sign_tx)) (Yja sign_tx) (Ycq pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yja sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YUA(row_price[] (Yja sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI YbfH+(YlEM+0)+exit_fee).
Import Qdv6 Qdv8 Qdv9 Qdvn.
Definition small_entry:=Eval vm_compute in 1+(YI YbN+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+YlEN.
Import Qdvu Qdvs.
Definition small_quote:=Qdvu.surcharge Ywm small_entry pre_plain(Yja sign_tx) (Ycq pre_rows).
Import Qdvv QdMf QdLo Qav.
Definition first_op:=Qc1.fresh_tx_call.
Definition later_op:=Yde false.
Definition first_quote:=row_price[] (Yja sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YUA first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YUA(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 35360000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb Ywm credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qdvu.surcharge Yja YqS message_rows row_table way_table exit_price row_price row_quote YMs YeZ tx_loops copy_price warm_price slots_price Ykni Yknj del_paid_price deep_quote.
Theorem both_local:YluI QG.entry_call start ->(forall x,reached QG.entry_call start Yal x ->Y8 x) ->List.Forall(YbV QG.entry_call start)YqS ->Yb7 Ywm QG.entry_call start(Yh guestFn_set_delegation)QdvS.YltO ->
row_counts start ->Y9N QG.entry_call start tx_loops ->Yb2 QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Yb2 QG.entry_call start(Yh guestFn_state_restore)QdYI.capped_restore_price ->
(forall u,reached QG.entry_call start Yjk u ->Yb2 Yjk u(Yh guestFn_state_restore)QWu.YLU) ->
(forall sys s,reached QG.entry_call start Yal sys ->reached Yal sys merge_program s ->Qc9.YbL s merge_program Ykms) ->
(forall sys,reached QG.entry_call start Yal sys ->Yb7 Ywm Yal sys(Yh guestFn_run_frames)joint_frames_total) ->
Yb7 Ywm QG.entry_call start YkYq del_paid_price ->
forall x,reached QG.entry_call start Yal x ->mapped x ->has_heap x ->cheap_destroys Yal x ->
(forall p,reached Yal x QaL.preparation p ->Yb2 QaL.preparation p(Yh guestFn_state_restore)QWu.YLU) ->
(forall s en,reached Yal x Ycg s ->reached Ycg s(Yh guestFn_frame_start)en ->Yl en=Yl s ->
Qdan.pairs_ok(Yh guestFn_frame_start)en) ->
forall d,Yb7 Ywm Yal x YcSl(low_builder+low_both*d) ->
Yb2 Yal x merge_program(YlEM+YlEN*d) ->
Yfx credit_rate x Yal(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx Destroy PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(YbV Yal x)sign_tx).
{ apply List.Forall_cons;[refine(QdNX.put_given _ _ _ _ _ _(Yknv _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ Yknr(Yknv _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykns _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YlsA _ _ _ M Rx);apply YlgL;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(Yknw _ _ _ _ Rx a). }
pose proof(YHM Yal x sign_tx Gl)as E.
assert(Seed:Yeh Ywm Yal x(Ycq pre_seed))by exact(Yko1 _ _ _ _ _ _ _ Yl01(Frames x Rx) (Yko1 _ _ _[]_ _ _ Yfvp(YlA _ _ _ _ _ _ _ Rx Rows) (Yko2 _ _ _))).
pose proof(way_table_ok Ywm Yal x[] (Yja sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:Yeh Ywm Yal x(Ycq depth_rows)).
{ refine(YHV Ywm Yal x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(YluE Ywm sign_tx early_rows prep_fee launch_fee message_fee Yal x(YP _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc5 _ _ _ _ _(proj1 M) (Yn _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:Yb7 Ywm Yal x Yjk tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(YbV Yjk u)tail_tx).
{ apply List.Forall_cons.
- refine(QdNX.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(Yknw _ _ _ _ Hit a). }
pose proof(YHM _ _ _ Special)as ET.
exact(YlOf _ _ _ Ywm Yjk u(YWi _ _[]_ ET(List.Forall_nil _))ET(Yko2 _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yeh Ywm Yal x(Ycq create_rows)).
{ refine(YHV _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(Qdvk.prefix_ok 10%nat tail_fee _ _ _ Ywm Yal x
(YWi _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok Ywm Yal x[] (Yja sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Yb7 Ywm Yal x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yknp as(_&R2&R3&_);destruct Yknq as(_&_&_&S4&S5&_).
pose proof(YHM QG.entry_call start YqS G)as Orig.
assert(Empty:Y9N QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc5 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(QdvC.YlsU Ywm start Loops s Rs). }
destruct(YkYU p)eqn:Sl.
{ pose proof(Yc5 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(QdvC.YlsV Ywm start Loops s Rs). }
pose proof(Yc5 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl2z in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Yb7 Ywm Yal x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ycq pre_rows)400%nat Ywm Yal x(YWi Yal x tx_loops(Yja sign_tx)E(Yknz _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Yb7 Ywm Yal x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Yb7 Ywm Yal x short_exit exit_fee).
{ exact(Ykid Ywm Yal x[] (Yja sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yko2 _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Yb7 Ywm Yal x YlEB(small_exit+YlEN*d)).
{ eapply YkgP;[refine(paid_seq _ _ _ YbfH short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(YlEM+YlEN*d)0).
+intros ps body rt H;pose proof Ykns as D;rewrite H in D;injection D as ->.
exact(YzW Ywm Yal x merge_program(YlEM+YlEN*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,YbfH;lia. }
eapply YkgP;[refine(paid_seq _ _ _ YbN YlEB _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof Yknt as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YI YbN+(low_builder+0)+small_exit)).
unfold YbN,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Yb7 c Yal x first_op first_cost).
{ intro c;exact(Ykid c Yal x[] (Yja sign_tx) []first_op first_cost E(List.Forall_nil _) (Yko2 _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:YluI Yal x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qdvu.surcharge_ok Ywm small_entry pre_plain(Yja sign_tx) (Ycq pre_rows)Yal x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Yb7 credit_rate Yal x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YME Ywm credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(YluO credit_rate Yal x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import QdXP.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yja YqS)both_iteration_rows Ydv with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YUA(row_price[] (Yja YqS)both_iteration_rows Ydv)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(YbV QG.entry_call start)YqS ->Yb7 both_rate QG.entry_call start Yal small_flat ->
Yb7 both_rate QG.entry_call start Ydv both_iteration_flat.
Proof.
intros G P;refine(Ykid both_rate QG.entry_call start[] (Yja YqS)both_iteration_rows Ydv both_iteration_flat(YHM _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Yko1 _ _ _ _ _ _ _ Yknu P(Yko1 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yko2 _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YME decode_rate both_rate _ _ _ _ _ Ms Hs(QdSM.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.


Print both_iteration_flat.
End Qdvw.

Module Qdvx.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhu QaN QcG Qdx QcY Ql3 QdMf Qdvp Qiq Qft Qdvq Qdvr.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start(Yde false)s ->heap_at s h ->
evaluate(Yde false,s)=(Some(panSem.Return ret),t) ->
exists ptr,Yo t ptr/\ w2n h+5968<=w2n ptr<=w2n Yz.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Yde false)s t h ret warm_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl At H E)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YluH _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YluH _ _ c tc(strlit "ak")52 56 8 key_rest ret hc
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yho key_rest d td(w2n hd)ret(YP _ _(proj1 M)_ _ Rd)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yo;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(Yau 24 32)with 4248 in Lb;change(Yau 56 8)with 1720 in Ld;lia.
Qed.
End Qdvx.

Module Qdvy.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdMf Qdvx.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yal s ->mapped s ->YaL s h fp sp ->YbI h fp sp ->
evaluate(Yal,s)=(Some(panSem.Return ret),t) ->
exists h',Yo t h' /\w2n h+row_bytes<=w2n h'<=w2n Yz.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc1.fresh_tx_call(Yde false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Qc1.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Yc1 s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),Ykgf in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ykgg en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgV fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P
(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Ydv st ->evaluate(Ydv,st)=(None,u) ->
sourceBase<=YQr st/\YQr st+row_bytes<=YQr u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykge start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yo st h)in Ph.
destruct(YaN YI Ydv st)as(k&W).
destruct(Yahe st u k(proj1 Ms)Run W)as
(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
destruct(Yho(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkYz start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgh _ _ Ph),(Ykgh _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQr s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQr s ->YQr s+row_bytes<=YQr u<=w2n Yz ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQr u)1 27968)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qdvy.

Module Qdvz.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf Qa4 Qc7 QdMf QdMg Qgk Qfp QaS QqD Qav.
Open Scope N_scope.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qld Qae Qdvy.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv b ->Yb2 QG.entry_call start Yek(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start Ydv u ->has_heap u).
{ intros u Ru;destruct(Ykge start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yao tx_guard s)eqn:En.
2:{ change Yek with(While tx_guard Ydv)in Work;rewrite Ybb in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Entry:has_heap s/\ room s<=251658241).
{ unfold Yao in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start Ydv(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(Ykge start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(YDg s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yz)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard Ydv(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEd Ydv eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Ydv))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:YFT C Ydv b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End Qdvz.

Module Qdw0.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf Qa4 Qc7 QdMf QdMg Qgk Qfp QaS QqD Qav.
Open Scope N_scope.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qld Qae Qdvy Qb5 QaB.
Theorem YluP {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YaV u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y8 u).
{ eapply(YkR(Ykz "process_unchecked_system_transaction")start u YaV 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(YDg u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yz)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv b ->Yb7 C QG.entry_call start Yek(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard Ydv(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEd Ydv eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Ydv))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End Qdw0.

Module Qdw1.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK Qsx QLF QQ Qad Qae Qgv Qbc Qo0 QZ Qay Qf0 Qaw QaD QNL QaO.
Import alignment.
Import list.
Import QagT QaBg.

Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB.

Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD.

Import QYP.

Import QPL QagT QaBg QaB QdAI QdRn QaBM QdGj Qjd Qak QaG QaK Qdh Qaw QaD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition good_rows {F}(Good:word 64->Prop)(s:state 64 F)(d:word 64)(n:N):=
forall i,i<n ->exists w,Yj s d(8*i)=Word w/\Good w.
Definition list_state {F}(Good:word 64->Prop)(s:state 64 F)(l:word 64):=exists hp d n c,
Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\Yfa s l d n c/\0<c/\n<=c/\
w2n l+24<=w2n d/\w2n d+8*c<=w2n hp/\((n=0 \/aligned 3 d) /\w2n l+8*c<=w2n d+128/\ (exists exponent:N,c=2^exponent)) /\good_rows Good s d n.
Lemma slot_base_aligned(base:word 64)n:w2n base+n*8<dimword 64 ->aligned 3(base+n2w n*n2w 8)%w ->aligned 3 base.
Proof.
intros Fit A;apply aligned_w2n in A;apply aligned_w2n.
rewrite word_mul_n2w,Yq in A by exact Fit.
change(2^3)with 8 in*;rewrite N.Div0.mod_add in A;exact A.
Qed.
Theorem pushed_list_state {F}(s z t:state 64 F)(Good:word 64->Prop)l key e rv value:
mapped s ->list_state Good s l ->
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->Good value ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
list_state Good t l.
Proof.
intros M(hp&data&n&cap&Heap&AlH&Limit&Words&Pos&Size&Header&End& (AlD&Space&Pow) &Rows)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
destruct(YeB0(YLy s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
assert(Old:forall i,i<n ->Yj z(if n<?cap then data else hp)(8*i)=Yj s data(8*i)).
{ intros i I;destruct(n<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w n:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMk(YLy s l)z l data(n2w n) (n2w cap) (n2w 8)rv eq_refl eq_refl B Len K Lt Run)as(_&_&Keep).
unfold Yj;rewrite Keep;[reflexivity|].
intro Clash;apply(f_equal w2n)in Clash;pose proof(w2n_lt hp);rewrite !Yq in Clash by lia;lia.
- apply N.ltb_ge in Room;assert(Eq:cap=n)by lia;subst cap.
destruct AlD as[Z|AlD];[lia|].
rewrite(N.mul_comm 8 i).
refine(Yl1E(YLy s l)z l hp n rv M Heap Limit Fit eq_refl eq_refl Len K data B AlD AlH(or_introl End)_ _ Pos Run i I);pose proof(w2n_lt hp);lia. }
destruct(YdWF s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
intros writer Val Gv Write.
destruct(YbH writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(Dom&At&Keep).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
set(stop:=if n<?cap then hp else Yab hp(n2w(8*cap*2)))in*.
assert(AlSlot:aligned 3(base+n2w n*n2w 8)%w).
{ apply YbYW;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dz.
change(memaddrs writer)with(memaddrs z)in Dom;rewrite Dz in Dom.
change(memaddrs(YLy s l))with(memaddrs s)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
assert(AlStop:aligned 3 stop)by(unfold stop;destruct(n<?cap);[exact AlH|exact(Ylo _ _)]).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n stop/\w2n stop<=w2n Yz).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End' &Lim').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).
exists stop,base,(n+1),capacity;split.
{ unfold Yo;rewrite(proj2(Ybj _ _ _ _ Write));exact Frontier. }
split;[exact AlStop|split;[exact Lim'|split]].
{ destruct New as(B' &N' &K');unfold Yfa,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia. }
split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[exact End'|split]]]].
{ split;[right;apply(slot_base_aligned base n);[lia|exact AlSlot]|].
split;[unfold base,capacity;destruct(n<?cap);lia|].
unfold capacity;destruct(n<?cap);[exact Pow|].
destruct Pow as(expo& ->);exists(N.succ expo);rewrite N.pow_succ_r' by lia;reflexivity. }
intros i I;destruct(N.eq_dec i n)as[->|Ne].
- exists value;split;[|exact Gv].
unfold Yj;rewrite<-At;f_equal;rewrite word_mul_n2w,N.mul_comm;reflexivity.
- destruct(Rows i ltac:(lia))as(w&Cell&G);exists w;split;[|exact G].
rewrite<-Cell,<-(Old i ltac:(lia));unfold Yj;apply Keep.
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia.
Qed.
Lemma loaded_cell {F}(s:state 64 F)e p w:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some(ValWord w) ->memory s p=Word w.
Proof.
intros E R;cbn[eval]in R;rewrite E in R;cbn[ValWord mem_load mem_load_f is_wf_shape]in R.
destruct(classical_dec _)in R;[|discriminate R];injection R as R;destruct(memory s p);congruence.
Qed.
 
Section Loop.
Context {F:Type}(Good:word 64->Prop)(P:footprint)(s0:state 64 F)(bo l lp:word 64)(c0:N).
Let Kept_word:=fun a:word 64=>P a \/Qcpq.Ypw a.
Hypothesis Source:forall i,i<c0 ->Kept_word(lp+n2w(i*8))%w/\exists w,Yj s0 lp(i*8)=Word w/\Good w.
Hypothesis Small:c0<4611686018427387904.
Hypothesis Cell:P(bo+n2w 40)%w.
Definition loop_inv(u:state 64 F):=mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yan u bo 40 l/\YBP u l P/\(forall a,Kept_word a ->memory u a=memory s0 a) /\list_state Good u l/\
Ya u(strlit "lp")lp/\Ya u(strlit "nl")(n2w c0) /\exists j,j<=c0/\Ya u(strlit "i")(n2w j).
Lemma loop_row u t w:loop_inv u ->eval u(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))=Some(ValWord w) ->w<>n2w 0 ->
evaluate(YvC,u)=(None,t) ->loop_inv t.
Proof.
intros(M&Bo&Slot&Live&Old&State&Lp&Nl&j&Jc&Ij)Test Nz Run.
assert(Lt:j<c0).
{ pose proof(Yk5D u _ _ _ _ _ Ij Nl Test Nz)as L.
rewrite small_less,!w2n_n2w,!N.mod_small in L by(rewrite ?w2n_n2w,?N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply N.ltb_lt in L;exact L. }
destruct(YfFE u t bo l P M Bo Slot Live Run)as(LiveT&Kept0).
assert(Kept:forall a,Kept_word a ->memory t a=memory u a).
{ intros a[A|A];[exact(Kept0 a A)|exact(Qcpq.Yj9W u t bo l P a M Bo Slot Live Run A)]. }
assert(Locals:forall k,QcH.keeps_local k YvC=true ->FLOOKUP(locals t)k=FLOOKUP(locals u)k)
by(intros k K;exact(QcH.YeG k(YvC,u)K _ _ Run(or_introl eq_refl))).
pose proof(YQ _ _ _ _ Run M)as Mt.
assert(BoT:FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yap _ _(proj1 block_output_name_checked) (_,u) (proj1 M) (eq_refl:keeps_key(strlit "bo")Ynq YvC=true)_ _ Run);exact Bo. }
assert(SlotT:Yan t bo 40 l).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj;rewrite Kept by(left;exact Cell);exact(proj2 Slot)]. }
assert(LpT:Ya t(strlit "lp")lp)by(unfold Ya;rewrite Locals by(vm_compute;reflexivity);exact Lp).
assert(NlT:Ya t(strlit "nl")(n2w c0))by(unfold Ya;rewrite Locals by(vm_compute;reflexivity);exact Nl).
enough(list_state Good t l/\Ya t(strlit "i")(n2w(j+1)))as(StateT&It).
{ split;[exact Mt|split;[exact BoT|split;[exact SlotT|split;[exact LiveT|split;[intros a A;rewrite Kept by exact A;exact(Old a A)|
split;[exact StateT|split;[exact LpT|split;[exact NlT|exists(j+1);split;[lia|exact It]]]]]]]]]. }
clear Locals LpT NlT SlotT BoT Mt LiveT Kept Kept0.
destruct Slot as(Dom&Ptr).
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&x&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call u(strlit "lst_push")(YZO false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtD _ _ _ _ Store)as(v&Val).
destruct(Yg0 _ _ _ Val)as[r ->].
destruct(YdVd false u pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YKW u _ _ _(Ydx u _ _ _ Bo)Dom Ptr)as Read.
change(eval u(Yba(strlit "bo")(YQE false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
set(writer:=set_var(YHR false)rv(set_locals(locals u)z))in*.
assert(Lw:Ya writer(strlit "lp")lp)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lp).
assert(Iw:Ya writer(strlit "i")(n2w j))by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ij).
assert(Addr:eval writer(YdLC(strlit "lp"))=Some(ValWord(lp+n2w(j*8))%w)).
{ exact(YdLI writer _ _ _ Lw Iw). }
pose proof(loaded_cell writer _ _ r Addr Val)as Here.
destruct(Source j Lt)as(Pj&g&Cg&Gg).
assert(Gr:Good r).
{ enough(E:Word r=(Word g:word_lab 64))by(injection E as ->;exact Gg).
rewrite<-Here,<-Cg;change(memory writer)with(memory z);unfold Yj;rewrite<-(Old _ Pj).
destruct Live as(hp&data&n&cap&Heap&Words&Pos&Size&Header& (End&Limit) &Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMm u l Kept_word).
{ apply(YdWE u l data hp n cap Kept_word M Heap Limit Fit Size B Len K).
- intros Spare a[A|A][E|E];[destruct(Sep a A)as(_&Head&Buffer)|destruct(Sep a A)as(_&Head&Buffer)|unfold Qcpq.Ypw in A..];apply(f_equal w2n)in E.
+rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a[A|A][(off&In&E)|(Over&Up)].
+destruct(Sep a A)as(Low&Head&_).
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+destruct(Sep a A)as(Low&Head&_);lia.
+unfold Qcpq.Ypw in A;destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+unfold Qcpq.Ypw in A;lia. }
destruct(Protected z rv Call)as(slot&_&Other);exact(proj2(Other _ Pj)). }
pose proof(pushed_list_state u z mid Good l(YHR false)(Y5O false)rv r M State Call Val Gr Store)as After.
destruct(YcX _ _ _ _ Step)as(value&Inc& ->).
split;[exact After|].
assert(Im:Ya mid(strlit "i")(n2w j))by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ Store));exact Iw).
pose proof(Ybd mid(strlit "i")_(n2w 1)Im)as V.
rewrite V in Inc;injection Inc as<-.
rewrite word_add_n2w;unfold Ya,YcQ;cbn[set_locals set_var locals res_var].
destruct(FLOOKUP(locals u)(YHR false));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM].
all:reflexivity.
Qed.
Theorem raw_loop_rows s t:loop_inv s ->evaluate(Ysw,s)=(None,t) ->loop_inv t.
Proof.
intros I Run.
refine(proj1(Yk54 loop_inv _ YvC eq_refl _ _ _ s t I Run)).
- intros u A;exact A.
- reflexivity.
- intros u z w A;exact(loop_row u z w A).
Qed.
End Loop.
End Qdw1.

Module Qdw2.
Import Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qao QrX QaO Qbl Qdh Qp4 QaH Qft QfO Qcs QbN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Qdx QaG Qac QaK Qax QzU QW5 QM2 QOT QQD QLm QcGr QXr QVf QW3 Qel Qcb Qak QZG QBL QaN Qka QcY QYP QKD QQf Qsx Qf0 QaD Qa0 QcmU QcG QZS QXe.

Import Qcpq Qcpp QcqO.

Import Q9l QcuH.

Import Qbh Q0V QcuI Qdw1.
Local Opaque evaluate guestAst Yi.
 
Definition rows_state {F}(Good:word 64->Prop)(s:state 64 F)(raw stb:word 64):=list_state Good s raw/\
forall d n c d2 n2 c2,Yfa s raw d n c ->Yfa s stb d2 n2 c2 ->8*c<=w2n Yz ->8*c2<=w2n Yz ->
YU d(8*c)d2(8*c2).
Lemma cap_same(c c1:N):(n2w c:word 64)=n2w c1 ->8*c<=w2n Yz ->8*c1<=w2n Yz ->c=c1.
Proof.
intros E A B;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E;[exact E|..];
change(w2n Yz)with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma words_same {F}(s:state 64 F)l d n c d1 n1 c1:Yfa s l d n c ->Yfa s l d1 n1 c1 ->
8*c<=w2n Yz ->8*c1<=w2n Yz ->d=d1/\c=c1.
Proof.
intros(A&_&B)(A1&_&B1)Lc Lc1;rewrite A in A1;rewrite B in B1.
split;[congruence|exact(cap_same c c1 ltac:(congruence)Lc Lc1)].
Qed.
Lemma moved_weaken {F}(f g l d0:word 64)c0(s:state 64 F):w2n g<=w2n f ->YJL f l d0 c0 s ->YJL g l d0 c0 s.
Proof.
intros L(hp&d&n&c&H&Sp&W&A&B&C&E&G&P);exists hp,d,n,c.
split;[exact H|split;[lia|split;[exact W|split;[exact A|split;[exact B|split;[exact C|split;[exact E|split;[exact G|]]]]]]]].
destruct P as[P|P];[left;exact P|right;lia].
Qed.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyX bo rcs j).
Local Abbreviation Inv0:=(YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhl:=(Q9l.Yhl bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log Yhl).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhl caller).
Hypothesis Free:YKA O item bs arr tx msg Yhl.
Hypothesis Facts:Q9l.YjBQ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YU raw 24 sd(8*sc).
Hypothesis Apart:YU rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:good_rows Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->Steady0(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\w2n raw+8*rc<=w2n rd+128/\ (exists exponent:N,rc=2^exponent).
Definition source_at(z:S):=exists hz lp c0,Yo z hz/\Ya z(strlit "lp")lp/\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\
c0<=4294967296/\forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(w2n a+8<=w2n hz/\outside Yhl a \/Ypw a) /\
exists w,Yj z lp(i*8)=Word w/\Good w.

 
Definition vectors_after(z w:S):=exists hz,Yo z hz/\
(YJL hz raw rd rc w/\YJL hz stb sd sc w) /\YjA(YM3(w2n hz))w/\
(forall k,List.In k(strlit "bs"::strlit "ts"::YTk) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hz ->outside Yhl a ->memory w a=memory z a.
Theorem rows_exit_rows z t:source_at z ->Inv0 z ->reached Yb0 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->
exists w u,rows_state Good w raw stb/\vectors_after z w/\reached Yb0 caller Yyg w/\Carry w/\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(Yyg,w)=(None,u) /\
Yy t=Yy u/\memaddrs t=memaddrs u/\be t=be u/\
(forall q y,reached receipt_rows z q y ->YOU q=true ->reached Yyg w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Source Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(Yj8n O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb0 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj8v Yb0 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
assert(Oct:forall o,List.In o[0;8;16] ->o<=16)by(intros o Io;cbn in Io;clear -Io;intuition lia).
 
destruct(Yj8o[strlit "out"]store_leaf Yqo(fun f _=>YjBK f)receipt_rows z
(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))
ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])
ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybj _ _ _ _ Ev));exact E|rewrite(proj2(Ybj _ _ _ _ Ev));exact G])
ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjBL u0 t0 f args b ls rt v(YP _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])
receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(Ysw,z)=(None,?m),B:caller_path _ _ _ Yz7 ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YQ _ _ _ _ Loop Mz)as M1.
 
set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhl a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\(outside Yhl a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);pose proof(Oct o Io);lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);pose proof(Oct o Io);lia. }
assert(Below:forall b len,Yhl b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc0 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhl raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhl rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhl stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhl sd(8*sc))by(right;right;right;split;reflexivity).
destruct(Q9l.YXA O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;pose proof(Oct o Io);lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8l O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9l.YMO O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YfFF z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
assert(Start:forall l d count cap off,Yfa z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->Yhl d(8*cap) ->off=0 ->YJL hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,Yfa caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->Yfa z l d count cap).
{ intros l d count cap(V1&V2&V3)Hw;unfold Yfa,Yj in*;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_&_&VRaw&PosRaw&SizeRaw&HdRaw&WRaw).
pose proof Stb as(_&_&VStb&PosStb&SizeStb&HdStb&WStb).
pose proof(YjID z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(Yj8h Ysw z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
 
destruct Source as(hs&lp&c0&Hs&Lp&Nl&Iz&C0&Src).
pose proof(Yc0 z hp hs H Hs)as Ehs;subst hs.
assert(Capped:w2n hp<=w2n Yz)by exact Lim.
assert(QState:list_state Good z raw).
{ exists hp,rd,rn,rc;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact(Wz _ _ _ _ VRaw WRaw)|split;[exact PosRaw|split;[exact SizeRaw|split;[exact HdRaw|split;[exact(Below _ _ Rrd)|split;[exact AlRd|]]]]]]]]].
intros i I;destruct(RowsC i I)as(w&Cw&Gw);exists w;split;[|exact Gw].
unfold Yj in*;rewrite(Sz _(RdIn i ltac:(lia)));exact Cw. }
assert(QInv:loop_inv Good P1 z bo raw lp c0 z).
{ split;[exact Mz|split;[exact Bz|split;[exact Slot1|split;[exact Live1|split;[reflexivity|split;[exact QState|split;[exact Lp|split;[exact Nl|exists 0;split;[lia|exact Iz]]]]]]]]]. }
assert(QSrc:forall i,i<c0 ->(P1(lp+n2w(i*8))%w \/Ypw(lp+n2w(i*8))%w) /\exists w,Yj z lp(i*8)=Word w/\Good w).
{ intros i I;destruct(Src i I)as([(A&B)|A] &R);(split;[|exact R]);[left;split;[exact A|left;exact B]|right;exact A]. }
destruct(raw_loop_rows Good P1 z bo raw lp c0 QSrc ltac:(lia)Slot40 z u1 QInv Loop)as(_&_&_&_&_& (qh&qd&qn&qc&Qh&_&_&Qw&Qpos&Qsize&Qhd&Qend&Qal&Qrows) &_).
pose proof(Yc0 u1 hp1 qh H1 Qh)as Eqh;subst qh.
assert(QPlace:(qd=rd/\qc=rc) \/w2n hp<=w2n qd).
{ destruct MovedRaw1 as(h2&d2&n2&c2&Hh2& (_&Lh2) &Vq&_&_&_&_&Eq2&Pl).
destruct(words_same u1 raw qd qn qc d2 n2 c2 Qw Vq ltac:(lia)ltac:(lia))as(-> & ->);exact Pl. }
clear Src QSrc QInv QState.
destruct(YfFX u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(Yhrc Yqo stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached Yz7 u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(Yj8f Yz7 u1(w2n hp)(proj1 M1)NoInit Yqo rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(Q9l.YXA O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YU in Hdr,Headers;pose proof(Oct o Io);lia. }
pose proof(Yc0 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yan x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yj in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8l O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(Q9l.YMO O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
 
set(P3:=fun a=>P2 a \/(w2n qd<=w2n a/\w2n a+8<=w2n qd+8*qc)).
assert(Growx1:w2n hp1<=w2n hx).
{ pose proof(Yj8f Yz7 u1(w2n hp1)(proj1 M1)NoInit Yqo rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as(h3&Hh3& (G3&_) &_).
pose proof(Yc0 x hx h3 Hx Hh3)as Eh3;(rewrite Eh3 in G3||rewrite<-Eh3 in G3);exact G3. }
assert(Edz:dz=sd/\cz=sc).
{ pose proof(Below _ _ Rsd);exact(words_same z stb dz nz cz sd sn sc Vz(Wz _ _ _ _ VStb WStb)ltac:(lia)ltac:(lia)). }
destruct Edz as(-> & ->).
assert(Live2:YBP x stb P3).
{ exists hx,sd,nz,sc;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
unfold Yfa,Yj in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a[I|(I1&I2)];[destruct(Sep a I);split;[lia|assumption]|].
pose proof(Below _ _ Rstb);pose proof(Below _ _ Rsd);split;[lia|].
destruct QPlace as[(-> & ->)|Far];[|lia].
unfold YU in Hdr,Data,Apart;lia. }
assert(StbX:YJL hx stb sd sc x).
{ exists hx,sd,sn,sc;split;[exact Hx|split;[lia|split;[|split;[exact PosStb|split;[exact SizeStb|split;[lia|split;[exact HdStb|split;[pose proof(Below _ _ Rsd);lia|left;auto]]]]]]]].
assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold Yfa,Yj in*;rewrite !Hw by(cbn;auto);exact Vq. }
assert(MovedStb:YJL hp stb sd sc x).
{ refine(YjIA hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite<-(Yc0 z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
destruct(push_step_moved caller x t1 bo stb P3 hx sd sc Mc Atx Mx Bx Slot72x Live2 StbX Push)as(w&u&MovedWX&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
pose proof(moved_weaken hx hp stb sd sc w Growx MovedWX)as MovedW.
assert(MovedRaw:YJL hp raw rd rc w).
{ pose proof(Yj8f Yz7 u1(w2n hp1)(proj1 M1)NoInit Yqo rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &_).
refine(YjIA hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite<-(Yc0 u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YTk) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z/\be w=be z/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside Yhl a ->memory w a=memory z a).
{ split;[|split;[|split]].
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(left;exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
 
assert(Extra:rows_state Good w raw stb).
{ pose proof(Yj8f Yz7 u1(w2n hp1)(proj1 M1)NoInit Yqo rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw&Hw& (Groww&Limw) &Alw).
assert(Same:forall o,List.In o[0;8;16] ->memory w(raw+n2w o)%w=memory u1(raw+n2w o)%w).
{ intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Vw:Yfa w raw qd qn qc)by(unfold Yfa,Yj in*;rewrite !Same by(cbn;auto);exact Qw).
split.
- exists hw,qd,qn,qc;split;[exact Hw|split;[exact Alw|split;[exact Limw|split;[exact Vw|split;[exact Qpos|split;[exact Qsize|split;[exact Qhd|split;[lia|split;[exact Qal|]]]]]]]]].
intros i I;destruct(Qrows i I)as(v&Cv&Gv);exists v;split;[|exact Gv].
assert(Ei:w2n(qd+n2w(8*i))%w=w2n qd+8*i)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hp1);lia]).
unfold Yj in*;rewrite Kw by(right;rewrite Ei;lia);rewrite Keep2 by(rewrite Ei;lia);exact Cv.
- intros dA nA cA dB nB cB V V2 Lc Lc2.
destruct(words_same w raw dA nA cA qd qn qc V Vw Lc ltac:(lia))as(-> & ->).
destruct MovedWX as(h3&d3&n3&c3&Hh3& (_&Lh3) &V3&_&_&_&_&Eq3&Pl).
destruct(words_same w stb dB nB cB d3 n3 c3 V2 V3 Lc2 ltac:(lia))as(-> & ->).
pose proof(Below _ _ Rsd).
destruct Pl as[(-> & ->)|Far];[|left;lia].
destruct QPlace as[(-> & ->)|Far];[exact Apart|right;lia]. }
exists w,u;split;[exact Extra|];split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(Q9l.YMO O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1&St2&St3&St4).
exact(Yj8m O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhl Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y2O Yqo YOU late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjBN _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-  
intros c Nl0 Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcH.YeG(strlit "nl")(Ysw,z)YjBM _ _ Loop(or_introl eq_refl));exact Nl0).
rewrite(Sw a Hi).
rewrite(YjBJ u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit
(cut_path_reaches _ _ _ _ _(Yhrc Yqo stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Yj9X z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End Qdw2.

Module Qdw3.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QaR QKD Qf0 Qdx Qac QcuH QcuI QcuJ.

Import QcuK QYP Qdw1 Qdw2.
Local Opaque evaluate guestAst Yi.
 
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhl bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Ya9 start ws.
Hypothesis Storage:YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb0,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YU raw 24 sd(8*sc).
Hypothesis Caps:3<=rc/\3<=sc.
Hypothesis Apart:YU rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:good_rows Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->steady O bs log(YyX bo rcs j)(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\w2n raw+8*rc<=w2n rd+128/\ (exists exponent:N,rc=2^exponent).
Hypothesis Source:forall z,YG1 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->
reached Yb0 caller receipt_rows z ->source_at bo rcs j raw rd stb sd rc sc Good z.
Theorem prefix_rows:rows_state Good u raw stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
pose proof(proj2(YjBs O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YjBt O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_&Free&Before&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(rows_exit_rows O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers Apart Good RowsC RdIn AlRd z t(Source z Inv Hz At)Inv At Tail)
as(w&v&RowsW& (hz&H& (Mraw&Mstb) &Ptr&Nm&Dm&Bt&Wr) &Atw&C&Out&Last&E1&E2&E3&_&Keep).
assert(Cw:YjBj O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(Yj9B caller z w(Hz Nz)_)].
destruct(YjBp z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(fresh_packet O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop&Stop&Grow&Pw).
set(Y:=with_fresh O hz stop)in*.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Layout Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)
by(intros s q A1 A2 A3 A4;exact(Yj8j Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(YjIE O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(Yj8i Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(Yj8O Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_&Pt&Kt).
exact(Yj8k Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(Yj7y bs tx log msg fence first x y ls Kt)). }
assert(F1:Yy u=Yy cut)by exact(f_equal(@Yy HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
 
destruct Rows as(Raw&Stb&_).
assert(Hw:Yo w stop)by exact Stop.
assert(HSame:forall off l d count cap,YjBP O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->
forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros off l d count cap(_&_&_&_&_&_&Head)o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
pose proof(HSame 40 raw rd rn rc Raw)as SameR;pose proof(HSame 72 stb sd sn sc Stb)as SameS.
destruct(proj1(proj2 Pz))as(h&_&_&_&Hh&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 z hz h H Hh)as E;subst h.
destruct(proj1(proj2(proj1 Ju)))as(top&_&_&_&Htop&Altop&Max&_&_&_&_&_&_&_&_&_&_&_&_&BoundY).
destruct RowsW as((hw&d&n1&c&Hhw&Alw&Lw&Vw&Pos&Size&Hd&End&AlD&RowsD) &ApartW).
pose proof(Yc0 w stop hw Hw Hhw)as E;subst hw.
assert(Place:((d=rd/\c=rc) \/w2n hz<=w2n d) /\rc<=c).
{ destruct Mraw as(h2&d2&n2&c2&Hh2& (_&Lh2) &V2&_&_&C2&_&Eq2&Pl).
destruct(words_same w raw d n1 c d2 n2 c2 Vw V2 ltac:(lia)ltac:(lia))as(-> & ->);split;[exact Pl|exact C2]. }
destruct Place as(Place&Three).
assert(Low:w2n log+YJ<=w2n hz/\w2n(YE bs)+64<=w2n hz).
{ destruct Raw as(_&_&_&_&_&_&Head).
destruct(proj1(Head 0 ltac:(cbn;auto)))as(b&len&Ob&L1&L2&_);pose proof(Bounds b len Ob);lia. }
assert(EndU:w2n d+8*c<=w2n top).
{ destruct Place as[(-> & ->)|Far].
- destruct(Free rd(8*rc)(or_intror(or_introl(or_intror(conj eq_refl eq_refl)))))as((B&L&I&Fit) &_);pose proof(BoundY B L(Inc _ _ I));lia.
- assert(I:Y d(8*c))by(right;lia);pose proof(BoundY d(8*c)I);lia. }
assert(DSame:forall i,i<n1 ->memory u(d+n2w(8*i))%w=memory w(d+n2w(8*i))%w).
{ intros i I;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct Place as[(-> & ->)|Far].
- destruct(proj1(RdIn i ltac:(lia)))as(b&len&Ob&Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest).
- exists d,(8*c);split;[right;lia|split;[lia|split;[lia|]]].
unfold YB;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
split.
- exists top,d,n1,c;split;[exact Htop|split;[exact Altop|split;[exact Max|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[exact EndU|split;[exact AlD|]]]]]]]]].
+unfold Yfa,Yj in*;rewrite !SameR by(cbn;auto);exact Vw.
+intros i I;destruct(RowsD i I)as(g&Cg&Gg);exists g;split;[|exact Gg];unfold Yj in*;rewrite(DSame i I);exact Cg.
- intros d1 m c1 d2 m2 c2 V1 V2 L1 L2;refine(ApartW d1 m c1 d2 m2 c2 _ _ L1 L2);unfold Yfa,Yj in*.
+rewrite<-!SameR by(cbn;auto);exact V1.
+rewrite<-!SameS by(cbn;auto);exact V2.
Qed.
End Exit.
End Qdw3.

Module Qdw4.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QaR QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qfn Qn6 QcrX Ql7 QfJ QvC Qy2 Qzi QuF QTV QLd QL4 QcJ QaA QmF Qbz QIP Qbb QN Qad.

Import QcuR QEb QcqC QdMy QdRl Qdw1 Qdw2 Qdw3 QdRs.
Import Logic.FunctionalExtensionality.
Local Opaque evaluate guestAst Yi.
 
Definition row_below(hc w:word 64):=w2n YG<=w2n w/\w2n w+40<=w2n hc.
Lemma before_writes_index(bo rcs:word 64)j j1:(n2w j:word 64)=n2w j1 ->YyX bo rcs j=YyX bo rcs j1.
Proof.
intro E.
assert(X:forall h:bool,(rcs+n2w(16*j+(if h then 8 else 0)))%w=(rcs+n2w(16*j1+(if h then 8 else 0)))%w).
{ intro h;rewrite<-!word_add_n2w,<-!word_mul_n2w,E;reflexivity. }
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold YyX.
assert(Y:(fun h:bool=>b=(rcs+n2w(16*j+(if h then 8 else 0)))%w)=(fun h:bool=>b=(rcs+n2w(16*j1+(if h then 8 else 0)))%w))
by(apply functional_extensionality;intro h;rewrite X;reflexivity).
exact(f_equal(fun Q=>len=8/\((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/ex Q))Y).
Qed.
Lemma prefix_writes_index(bo rcs:word 64)j j1 raw rd stb sd rc sc:(n2w j:word 64)=n2w j1 ->
Yhl bo rcs j raw rd stb sd rc sc=Yhl bo rcs j1 raw rd stb sd rc sc.
Proof.
intro E;pose proof(before_writes_index bo rcs j j1 E)as W.
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold Yhl.
exact(f_equal(fun Q=>Q b len \/((b=raw/\len=24) \/(b=rd/\len=8*rc)) \/(b=stb/\len=24) \/(b=sd/\len=8*sc))W).
Qed.
Lemma storage_index O item bs bo arr tx log msg fence first be0 rcs skey fee j j1 raw rd stb sd rn rc sn sc out del(caller:S):
(n2w j:word 64)=n2w j1 ->w2n rcs+16*j1+24<dimword 64 ->
YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller ->
YQR O item bs bo arr tx log msg fence first be0 rcs skey fee j1 raw rd stb sd rn rc sn sc out del caller.
Proof.
intros E Low(Scr&Free&Early&Rows&Scan&Pub).
pose proof(before_writes_index bo rcs j j1 E)as W0.
pose proof(prefix_writes_index bo rcs j j1 raw rd stb sd rc sc E)as W1.
split;[exact Scr|split;[rewrite<-W1;exact Free|split;[|split;[|split;[rewrite<-W1;exact Scan|]]]]].
- unfold Yj8w in*;rewrite<-E,<-W0;exact Early.
- unfold YjBQ,YjBP in*;rewrite<-W1,<-W0;exact Rows.
- intro Nz;destruct(Pub Nz)as(logs&hp&A1&A2&A3&A4&A5&A6&A7&A8&A9&_).
assert(Same:j=j1).
{ pose proof(w2n_lt out);apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. }
subst j1;exact(Pub Nz).
Qed.
Lemma rows_from_storage O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)
input ctxt s0 k lower(caller cut u:S)(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeu caller ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yb0,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yo caller hc ->
Ya9 start ws ->Yrc O ws item bs pl rows n bo arr tx log buf fence first ->
YQR O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->
Yol O ws item bs pl rows n bo arr tx log buf msg fence first caller ->
(forall b len,Yhl bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->
Y7 caller bs tx msg fence first(fun p l=>p=packet/\l=96) ->YdW5 caller packet ->
w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->
w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->
YU rdata(8*rcap)sdata(8*scap) ->(rn=0 \/aligned 3 rdata) /\w2n raw+8*rcap<=w2n rdata+128/\ (exists exponent:N,rcap=2^exponent) ->good_rows(row_below hc)caller rdata rn ->
O rdata(8*rcap) ->w2n log+YJ<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
(forall en,reached Yb0 caller(Yh guestFn_encode_receipt)en ->YjAh en) ->
(del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yl19 caller packet) ->
rows_state(row_below hc)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC RdO LogRd KeyRd Logs NoTable Table.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart
(row_below hc)RowsC _ AlRd _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yq;lia).
split.
+exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YB;lia]]].
+intros b len(-> & [(c1&C1& ->)|(h1& ->)]);right.
*assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
*assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yq by lia;lia.
- intros z Inv Hz Az.
destruct(Yl1N O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table hc z Hc0 Inv Hz Az)
as(lp&c0&Lp&Nl&Iz&Small0&Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz&_&_&_&Hhz&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|]]]]].
intros i I a;destruct(Cells i I)as(Place&w&Hw&Good);split;[|exists w;exact(conj Hw Good)].
destruct Place as[(((b&len&Ob&_&_&Fit) &_) &Up)|Sc];[left|right;exact Sc].
split.
+pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem rows_after_message input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner
c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeu caller ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yb0,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->
Yo caller hc ->Ya caller(strlit "out")packet ->
YjGb start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->Ybz caller msg ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->
3<=rcap ->3<=scap ->w2n raw+24<=w2n stable ->
(forall b len,YiA raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
Y7 caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->
Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->
w2n YG<=w2n bo ->w2n log+YJ<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
YU rdata(8*rcap)sdata(8*scap) ->(rn=0 \/aligned 3 rdata) /\w2n raw+8*rcap<=w2n rdata+128/\ (exists exponent:N,rcap=2^exponent) ->good_rows(row_below hc)caller rdata rn ->
YkiF caller(fun _=>True) ->
(Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) ->
(Yj caller packet 24<>Word(n2w 0) ->Yl19 caller packet) ->
rows_state(row_below hc)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)
WarmC((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd RowsC Inputs NoTable Table.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
set(V:=YiA raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yc0 caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhl bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo/\len=Yc6 bo arr)).
assert(OwnV:Y7 caller bs tx msg1 fence1 first1 VL).
{ refine(Yd0 caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Yc6;lia]. }
pose proof(YPH caller bs tx msg fence first O VL X(runtime_low caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjCv O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):Yol O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
 
pose proof Stor1 as(_&_& (_&_&_&Index0& (Rcs1&_) &_) &_& (Out0&DelC&_) &_).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(storage_index O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,Yhl bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)
by(intros b len I;apply Older;rewrite(prefix_writes_index bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:Y7 caller bs tx msg fence first(fun p l=>p=packet/\l=96)).
{ refine(runtime_within caller bs tx msg fence first X _ RtX _);intros b len(-> & ->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rn0.
destruct Inputs as(o&Oo&_&Sponge&Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(rows_from_storage O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC
ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re)
(fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End Qdw4.

Module Qdw5.
Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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









Import QXX.



















Import QWA QZf.

Import QOn QVK QWZ Qty QeH.







Import QOP.







Import QYS.

Import Qxs Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI QMj QVM QH7 QWT QXK QWe QS3 QTg QWy QUn QVU.

Import QT4 QHB QXW QYu QSA QM9 QaI QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ QDJ Q8a.

Import QOA Qdr.

Import Q9j QBg Q9i QR8 QDA.


Import QvL QIP QaR QaA Qw7 QA0 QrJ QbG QsF QI1 QxP QCn Qy4 Qd5 Qa8 QmF Qpv Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX QEJ Qd0 QFm Q9k Q43 Q3m Qir Q9p QRV Q2r Q2i Qv3 QT8 QXi Qcga Qcgc QVY QOw Qsl QMh Q9X QK1 Qkj QcnU Qb8t QfJ Qcnf Qcna Qcnc QUB Qt2 Q3c QchG QchE QchD Q9V QTu QUz QYJ QOK Qc8t Qcaj Q2Y QfH QMF Q4b QchP.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw QfT QlG Qoi QdV Qe9 Qh5 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qcj Qbt Qcc QoG Qol QV5 Qg6 QmQ Qcng Q20.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcoP Q7u QcuN QdDH QdDQ QdDU QdDV.

Import QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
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









Import QXX.



















Import QWA QZf.

Import QOn QVK QWZ Qty QeH.







Import QOP.







Import QYS.

Import Qxs Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QWq QYH QYI QMj QVM QH7 QWT QXK QWe QS3 QTg QWy QUn QVU.

Import QT4 QHB QXW QYu QSA QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ QDJ Q8a.

Import QOA Qdr.

Import Q9j QBg Q9i QR8 QDA.


Import QvL QIP QaR QaA Qw7 QA0 QrJ QbG QsF QI1 QxP QCn Qy4 Qd5 Qa8 QmF Qpv Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX QEJ Qd0 QFm Q9k Q43 Q3m Qir Q9p QRV Q2r Q2i QXi Qcga Qcgc QVY QOw Qsl QMh Q9X QK1 Qkj QcnU Qb8t QfJ Qcnf Qcna Q3c QchE QchD Q9V QTu QYJ QOK Qc8t Qcaj Q2Y QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.





Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QIZ Qax Qa9 QbA Qcl Qbs Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qb9 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qrx Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qcj Qbt Qcc QoG Qol QV5 QmQ.


Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob QcoW Q20 QchI Qcoc Qcng QchG QT8 QUz Qvw Qv3 QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qt2 QSG QCv Qre Qb5 QqF Qjb QdE QcB QuY Qcol.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QtL QL4 Q7u QcuN QcuP QdDH QdDQ QdDU QdDV.

Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Qa0 QOT QcmP QaN Qka Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT Q7u QcuP QcuD Qcuv Qcux QLd QCj QuF QvC Qy2 Qzi QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QcvF QdDH QdDQ QdDU QdDV.

Import QdDW QdID QdIL QdIG QcuE Qd7a Qcuw QcuR QcvI QdC.
Local Opaque evaluate Yi guestAst.
Import QcpO QcU Qdx QcY QIr Qd1d Qd6o QdC QbG QdRl QdRv QdN4 QdMy Qdw1 Qdw2 QdRx QdRy Qdw4 QdRR QdRu.
Local Opaque evaluate Yi guestAst.
Definition block_rows(raw stable:word 64)(s:S):=exists hp d n c d2 n2 c2,
Yo s hp/\w2n hp<=w2n Yz/\
Yfa s raw d n c/\0<c/\n<=c/\w2n raw+24<=w2n d/\w2n d+8*c<=w2n hp/\((n=0 \/aligned 3 d) /\w2n raw+8*c<=w2n d+128/\ (exists exponent:N,c=2^exponent)) /\good_rows(row_below hp)s d n/\
Yfa s stable d2 n2 c2/\w2n stable+24<=w2n d2/\w2n d2+8*c2<=w2n hp/\YU d(8*c)d2(8*c2).
Lemma count_same(a b0:N):(n2w a:word 64)=n2w b0 ->8*a<=w2n Yz ->8*b0<=w2n Yz ->a=b0.
Proof. exact(cap_same a b0). Qed.
Lemma row_below_up(hp top w:word 64):w2n hp<=w2n top ->row_below hp w ->row_below top w.
Proof. unfold row_below;lia. Qed.
Lemma block_rows_framed raw stable(s t:S)hp top:Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->
(forall a,w2n raw<=w2n a \/w2n stable<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->block_rows raw stable s ->block_rows raw stable t.
Proof.
intros H T Span Keep(h0&d&n&c&d2&n2&c2&H0&_& (A1&A2&A3) &Pos&Fit&Hd&Ed&Al&Good& (B1&B2&B3) &Hd2&Ed2&Apart).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
pose proof(w2n_lt hp)as Small.
exists top,d,n,c,d2,n2,c2.
assert(K:forall(l:word 64)o,w2n raw<=w2n l \/w2n stable<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yq;lia).
apply Keep;rewrite Eo;[destruct L;[left|right];lia|lia]. }
split;[exact T|split;[exact(proj2 Span)|split;[|split;[exact Pos|split;[exact Fit|split;[exact Hd|split;[lia|split;[exact Al|split;[|split;[|split;[exact Hd2|split;[lia|exact Apart]]]]]]]]]]]].
- unfold Yfa,Yj in*;rewrite !K by(first[left;exact(N.le_refl _)|lia]);auto.
- intros i I;destruct(Good i I)as(w&Hw&Bw);exists w;split;[|exact(row_below_up hp top w(proj1 Span)Bw)].
unfold Yj in*;rewrite K by(first[left;lia|lia]);exact Hw.
- unfold Yfa,Yj in*;rewrite !K by(first[right;exact(N.le_refl _)|lia]);auto.
Qed.
Lemma block_rows_log(s:S)bo raw stable:Yj s bo 40=Word raw ->w2n YG<=w2n raw ->block_rows raw stable s ->
exists data m cap,m<=8388608/\Yl0T s bo raw data m cap.
Proof.
intros Slot Low(hp&d&n&c&d2&n2&c2&H&Lim&Words&Pos&Fit&Hd&Ed& (_&Space& (e&Pow)) &Good&_).
exists d,n,c;split.
{ change(w2n Yz)with 2952790016 in Lim;change(w2n YG)with 2701132496 in Low.
assert(Small:e<=23).
{ destruct(N.le_gt_cases e 23);[assumption|].
assert(16777216<=c)by(rewrite Pow;change(2^24<=2^e);apply N.pow_le_mono_r;lia).
lia. }
assert(c<=8388608)by(rewrite Pow;change(2^e<=2^23);apply N.pow_le_mono_r;lia).
lia. }
exists hp;split;[exact H|split;[exact Slot|split;[exact Low|split]]].
- exact(conj Words(conj Pos(conj Fit(conj Hd(conj Ed Lim))))).
- exact Good.
Qed.
 
Theorem rows_through_step input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yl3 start bo pl bs cell ->reached QG.entry_call start YaV first ->
YbP first bo arr pl rows n bs cell ->
Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->
reached QG.entry_call start Yal en ->
evaluate(Yal,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
YA8 start bo arr pl rows n bs cell raw stable rcs en ->
YjHz en fin rv lower site ls mid val caller z u mark ->
Yl1P start lower en caller u fin bo arr pl rows n bs cell raw stable rcs ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->
Yl1U start low ->message_rows start low ->YkiN start low ->Yl1X start(low+13) ->
(forall caller,reached QG.entry_call start Yeu caller ->YkiF caller(fun _=>True)) ->
block_rows raw stable en ->block_rows raw stable fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Lists Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top&
Pt& (RCap&SCap) &VecE&World& (LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front) &Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF).
destruct New as(topU&PU&_&_& ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=YiA raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(HdRS:w2n raw+24<=w2n rdata/\w2n rdata+8*rcap<=w2n tx/\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? &_&_&_& (_&_&_& ? &_) &_);auto. }
destruct HdRS as(HdR&EdR&EdS).
 
pose proof(Yn _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YAJ _ _ _(YP _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)
by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State
(YjpW _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))
as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3) &_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_&
_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yo in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_& (Jc&_) &_).
assert(log3=log1).
{ rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YP _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
 
destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yo in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&FRn&_& (EdR1&_)) & (VWs&_&_&_& (EdS1&_))).
destruct(words_same en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _(YP _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))
as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yo in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:good_rows(row_below hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up tx hC w _ Bw);lia].
unfold Yj in*;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YB;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yl19 caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:YjZs(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q& [] &_)]. }
assert(RowsU:rows_state(row_below hC)u raw stable).
{ refine(rows_after_message input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs
log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC
D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3
(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU) &ApartU).
assert(hU=topU)by(unfold Yo in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(words_same u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(Yj64 caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YB;rewrite Yq by lia;lia. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[exact AlU|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1&Q2&Q3);unfold Yfa,Yj in*.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w&Hw&Bw);exists w;split;[|refine(row_below_up hC top w _ Bw);lia].
unfold Yj in*;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold Yfa,Yj in*;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End Qdw5.

Module Qdw6.
Import Qb8t Q4b QHB Q2o Qac QCn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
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
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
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
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


 
Import QdRT.
Definition YluQ(start:S)(lower:N):=
forall b last,reached QG.entry_call start YaV b ->reached YaV b Yfp last ->lower<=clock last ->
exists bo arr pl rows n bs c raw stable rcs nib data m cap,
Yl09 start bo arr pl rows n bs c raw stable rcs/\
Ya last(strlit "pl")pl/\
FLOOKUP(globals last)YaH=Some(ValWord nib) /\FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\
w2n nib+64<=w2n c/\w2n nib+64<=w2n pl/\
Yk97 start last bo arr pl rows n bs c/\
YA8 start bo arr pl rows n bs c raw stable rcs last/\
Y8V last bo arr/\m<=8388608/\Yl0T last bo raw data m cap.
Theorem YluR input ctxt s0 k high b last e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yl0A start(high+1) ->
YgD start ->
(forall b,reached QG.entry_call start YaV b ->YlC YaV b(YiN start)YduY) ->
(forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdRl start entry) ->
Yl0Y start ->YluQ start(high+1) ->
reached QG.entry_call start YaV b ->reached YaV b Yfp last ->
lreach Yfp last YA0 e ->high+1<=clock e ->
exists bo raw data m cap he,reached QG.entry_call start YA0 e/\Yo e he/\w2n he<=w2n Yz/\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\m<=8388608/\Yl0T e bo raw data m cap.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(YaE _ _ _ _(Yac _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Small&Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)
as(z&Rz&Wz&Req&Step).
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
assert(Hz:exists hz,Yo z hz).
{ destruct(Yl0G _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? &h&Hh&_);exists h;exact Hh. }
destruct Hz as(hz&Hz).
destruct(Yl0j input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae& (he&He&_&Le) &Rec&Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yz).
{ refine(Yo9 bloom_binding Yfp last e YA0(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yac _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yo in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
exists bo,raw,data,m,cap,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)Yfp last YA0 e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Way)));exact BoL. }
assert(Big:w2n Yz+4096<dimword 64)by(vm_compute;reflexivity).
destruct(Yl0G _ _ _ _ _ _ _ _ _ _ _ last Loop)as(d1&n1&k1&e1&m1&q1&B1).
destruct(Yl0G _ _ _ _ _ _ _ _ _ _ _ z Lz)as(d2&n2&k2&e2&m2&q2&B2).
assert(Same:d1=data/\k1=cap).
{ pose proof B1 as(h&_&_&_& ((A0&_&A16) &_&_&P2&P3) &_).
rewrite V0 in A0;rewrite V16 in A16;split;[congruence|].
assert(X:n2w cap=(n2w k1:word 64))by congruence.
apply(f_equal w2n)in X;rewrite !w2n_n2w,!N.mod_small in X by lia;now symmetry. }
destruct Same as(-> & ->).
assert(Keep:forall b len a,Yt9 last bo b len ->YB b len a ->memory e a=memory last a).
{ intros b0 len a J W;refine(eq_trans(Area b0 len a _ W)(Kz b0 len a J W)).
exact(proj1(Yl0H _ _ _ _ _ _ _ _ _ _ _ last z Loop Step b0 len)J). }
assert(Raws:Yt9 last bo raw 24)by exact(proj2(Yr8 last _ _ _ _ _ _ _ _ _ raw 24 B1)(or_introl(conj eq_refl eq_refl))).
assert(Datas:Yt9 last bo data(8*cap))by exact(proj2(Yr8 last _ _ _ _ _ _ _ _ _ data(8*cap)B1)(or_intror(or_introl(conj eq_refl eq_refl)))).
assert(RawHi:w2n raw+24<=w2n Yz)by lia.
split;[exact Small|].
refine(Yl0U last e bo raw data m cap hl he Hl He(conj Lo Le)_ _ _ Rows).
- destruct B1 as(_&_& (_&E1) &_);destruct B2 as(_&_& (_&E2) &_).
refine(eq_trans _(eq_trans E2(eq_sym E1))).
assert(BoH:w2n bo+88<=w2n Yz)by(pose proof(proj1(Yl0J start bo arr pl rows n bs c raw stable rcs last hl Loop Hl raw 24 Raws));lia).
apply Rec;rewrite Yq by lia;lia.
- intros q Q;apply(Keep raw 24 _ Raws);unfold YB;rewrite Yq by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia.
- intros i I;apply(Keep data(8*cap)_ Datas);unfold YB;rewrite Yq by lia;lia.
Qed.
 
End Qdw6.

Module Qdw7.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdCk QdD0 QdN QdRm QdRl Qd6u QdD1 QdCC.


Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.


Import QdDW QdHD QcvI QcvF QdHN Qre Qde Qcn QeM QJm Qyv Qlh QdRR Qdw4 QdRu Qdw5 Qdw6 QdRx QdRy QdRv QdN4 QdMy QdN6 QdMk QdS1 QdS2 QdS4 QdRK QdRS QdRk QE6 QeO.
Local Opaque evaluate Yi guestAst.
 
Lemma cuts_up(start:S)lo hi:lo<=hi ->YD QG.entry_call start lo ->YC QG.entry_call start lo ->
YD QG.entry_call start hi/\YC QG.entry_call start hi.
Proof.
intros Le U P;replace hi with(lo+(hi-lo))by lia;generalize(hi-lo)as d;clear Le.
induction d as[|d IH]using N.peano_ind;[rewrite N.add_0_r;exact(conj U P)|].
destruct IH as(U1&P1);replace(lo+N.succ d)with(lo+d+1)by lia;exact(Ycu _ _ _ U1 P1).
Qed.
Lemma fresh_rows bo arr raw stable(t:S):Yl1m bo arr raw stable t ->block_rows raw stable t.
Proof.
intros(rdata&sdata& (hp&H&_&_& (WR&_&_&HdR& (EdR&Lim)) & (WS&_&_&HdS& (EdS&_))) &Ra&As).
exists hp,rdata,0,16,sdata,0,16.
split;[exact H|split;[exact Lim|split;[exact WR|split;[lia|split;[lia|split;[exact HdR|split;[exact EdR|split;[split;[left;reflexivity|split;[lia|exists 4;reflexivity]]|split;[|split;[exact WS|split;[exact HdS|split;[exact EdS|]]]]]]]]]]]].
- intros i I;exfalso;lia.
- left;lia.
Qed.
 
Definition rows_ready(start:S)(low:N):=
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) /\
Yl1U start low/\message_rows start low/\YkiN start low/\Yl1X start(low+13) /\
(forall caller,reached QG.entry_call start Yeu caller ->YkiF caller(fun _=>True)).
Theorem rows_carried input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yhu start(high+1) ->Yf4 start(high+1) ->
Y4G start(high+1) ->YjJt start(high+1) ->rows_ready start high ->
Yl09 start bo arr pl rows n bs c raw stable rcs ->
Yl1j start(high+1)bo arr pl rows n bs c raw stable rcs(block_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YJG start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs Rs.
destruct(Yk9v start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_& ((rdata&rn&rcap&sdata&sn&scap&_&_& (_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_)) &_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
refine(block_rows_framed raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
exact(fresh_rows bo arr raw stable t(Yl1s input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)).
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(YjI0 start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
refine(rows_through_step input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark
D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers Ys).
refine(transaction_lists input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la
D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjpW _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjpW _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
Theorem rows_ready_holds input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->low+16<=clock start ->
YD QG.entry_call start(low+1) ->YC QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->rows_ready start low.
Proof.
set(lower:=low)in*;intros D start Meter Runs High U P Ends.
assert(Bound:lower<=clock start)by lia.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YzK input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjmc input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjKH input ctxt s0 k(lower+1)D U P Seeds
(Yjt6 start _(Yjt7 input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjJv input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave
(Yk0W input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)
Places Rb Cat Raw Stb Rcs At Time))). }
split;[exact Ends|split;[|split;[|split;[|split]]]].
- exact(Yl1V input ctxt s0 k lower D Meter U P Vectors Clears).
- exact(Yl1R input ctxt s0 k D Meter Runs lower Bound U P).
- exact(YkiP input ctxt s0 k D Meter Runs lower Bound U P).
- replace(lower+13)with(lower+7+6)by lia.
destruct(cuts_up start(lower+1)(lower+7+1)ltac:(lia)U P)as(U8&P8).
destruct(cuts_up start(lower+1)(lower+7+1+1)ltac:(lia)U P)as(U9&P9).
destruct(proj2 Meter(lower+7)U8 P8)as((_&Facts7) &_);destruct(Facts7 ltac:(lia))as((Seeds7& (_&_&Rest7&_) &_) &Setters7&Auth7&_).
destruct(Runs(lower+7+1)ltac:(lia)U9 P9)as(Txs7&_).
exact(Yl1Y input ctxt s0 k(lower+7)D U8 P8(YiT _ _ Setters7)Seeds7 Rest7(YjZd start(lower+7+1)Meter)
(proj1 Meter _ U9 P9) (Yn1 start(lower+7)(lower+7+1)ltac:(lia)Auth7)Txs7).
- refine(YkiU input ctxt s0 k lower D _ U P(YkhZ input ctxt s0 k D Meter Runs lower Bound U P)(YkiP input ctxt s0 k D Meter Runs lower Bound U P)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Theorem exit_facts_at input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->low+17<=clock start ->
YD QG.entry_call start(low+1) ->YC QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->YluQ start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts) &_);destruct(Facts ltac:(lia))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Yk0W input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(rows_ready_holds input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(Yl1y input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>block_rows raw stable)D U P Seeds Rest Txs Scans Writes
(fun bo arr pl rows n bs c raw stable rcs At=>rows_carried input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)
b last Rb Rl Tl)
as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
assert(Log:exists data m cap,m<=8388608/\Yl0T last bo raw data m cap).
{ pose proof(proj1 At)as Places;destruct Places as(b0&_&_&_&_&Sp&Cb&_&_&BoLo).
pose proof Loop as((rdata&rn&rcap&sdata&sn&scap&_&_&Rdy) &_).
pose proof(YjJd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rdy)as(_&_& (_&Slot) &_).
destruct Rdy as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
exact(block_rows_log last bo raw stable Slot ltac:(lia)Rows). }
destruct Log as(data&m&cap&Log).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Log))))))))).
Qed.
 
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem covered_exit_facts_hold:covered_starts(fun _ _ s0 k=>YjG 17 s0 k ->YluQ(set_clock k s0)(1+1)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3 YfK))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)
by(intros p s r t A Q;exact(YkhS 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(exit_facts_at input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End Qdw7.

Module Qdw8.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qev Qdq Qac Q2G QkZ QaNj QrW Qca Qaz Qf3 QaZF Qd6 QaYa Qou QaZI QaC.
Definition journal_output_regions key log bo arr b n:=YKd key bo arr b n \/ (b=log/\n=YJ).
Import Qlr Qan.
Theorem journal_floor input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall st,reached QG.entry_call start YaV st ->YaJ 2717909712(globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycyz input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvM YkN YoU b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YKr first hdr bo)by(change(YKr(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Yn9 first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Yn9(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ymz input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:Ycz first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycz6 input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaE _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(YfG start st b(proj1 M)Seen Visit)as ->.
change(YaJ 2717909712(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End Qdw8.

Module Qdw9.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.

Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdRT QdNa Qrm Qb5 QaB Qb0 Qbk QaT Qax QcU Qeq QcY Qdx QcG Qab Qaa QG QN QT QJ Qaf QQ QaS Qai QbH Qiz QOG Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdw8 Qdw QcHF QgW QaM.
Definition YluS(p:prog 64):=match p with While _(DecCall _ _ f _(Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition YluT f:=YccG f&&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry YIh YluS anywhere)(functions guestAst)=true/\
Ye7 YIh YluS anywhere QG.entry_call=true/\Ye7 YIh YluS anywhere Yek=false/\
forallb(YaG YluS QcG.writer_family)(functions guestAst)=true/\
YCI YaV=true/\
forallb(YaG YluS YluT)(functions guestAst)=true/\excludes_site YluS YluT Yj2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YluU input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yek s ->YaJ 2717909712(globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfm _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc5 YIh _ _ _ _ C R Mark)as Z;rewrite Yl0m in Z;destruct Z as[<-|[]].
pose proof(YP _ _ C _ _ R)as Cb.
refine(Yo9 YluS YaV b s Yek 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaT _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(Yj2,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;
destruct(YZy b _ YkN Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
refine(journal_floor input ctxt s0 k _ 0 D _(N.le_0_l _)U P b R).
eapply Yn;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End Qdw9.

Module QdwA.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf Qa4 Qc7 QdMf QdMg Qgk Qfp QaS QqD Qav.
Open Scope N_scope.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qld Qae.

Import Qb5 QaB Qdw9 QaS QdMf Qdvy.
Definition YluV b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->

YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Yb7 C QG.entry_call start Ydv b ->Yb7 C QG.entry_call start Yek(4+YluV b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard Ydv(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0)as(X&Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEd Ydv eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Ydv))with 4 in X.
destruct(YluU input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(Ykgh s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold YluV;nia|exact Heap].
Qed.
End QdwA.
