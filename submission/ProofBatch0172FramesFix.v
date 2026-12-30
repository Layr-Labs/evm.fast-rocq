From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0171 ProofBatch0172Heap ProofBatch0172EndRate ProofBatch0172Rate10 ProofBatch0064 ProofBatch0094 ProofBatch0096 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0107 ProofBatch0172RateFix ProofBatch0172Frames10 ProofBatch0172TightEnd ProofBatch0130.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.
From Galette.HOL.src.n_bit.words Require fcp_defs.

Local Opaque Qts.walk Q1e.lwalk QIB.grow QaWw.tier Qb7c.spine HeapPath.spine Q6k.YbFr QbIH.surcharge QbVR.prefix_quote QbVP.deep_quote Qb1b.pool QDW.awalk QdUZ.mwalk.

Module OpcodeFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QN QT.

Open Scope N_scope.
Import QJ9 QuR Qt9 Qyk Qnj Qts QwZ.
Import Qqg Qh4 words Q4e Q6A QLq QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d QIB Q3f Qb0O Qbs1 QceH QaWw Qb00 QbMl QbMm QbQ4 QbVG.
Import ListNotations.
Definition lean_rate:=ScanFix.lean_builder_rate.
Definition pre_new:=HeapPrecompile.pre_new.
Local Abbreviation ws_quote:=(grow lean_rate(known(Yeg extras)sharp_rows)Yii 100%nat[] (Yh guestFn_ws_get_account_optional)).
Definition optional_fee:=Eval vm_compute in HeapPairing.value ws_quote.
Lemma fast_checked:ws_quote=Some optional_fee.
Proof. vm_cast_no_check(eq_refl(Some optional_fee)). Qed.
Definition account_rates:= YkZ lean_rate(known(Yeg extras)sharp_rows)Yii 200 names[(strlit "ws_get_account_optional",([top],optional_fee));Ykb pre_new].
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(Ycg root start)extras ->
Yfc lean_rate root start(strlit "ws_get_account_optional",([top],optional_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal QNZ.body_of(eq_trans(eq_sym D)QdTY.ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(YmZ root start extras G) (Yot root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Lemma pre_entry {F} root(start:state 64 F)n:
Ych HeapPrecompile.lean_rate root start run_body n ->
Yfc lean_rate root start(Ykb n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal QNZ.body_of(eq_trans(eq_sym D)QQE.run_decl)). subst body.
refine(Q5l.YPG HeapPrecompile.lean_rate lean_rate s run_body _ _ _ M H(P s R M H));
[apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
Qed.
Definition YbMK:=YkZ lean_rate(YdXh YgIt)Yii 200(List.app Ygkv[(strlit "op_calldataload",[])])account_rates.
Definition rates:=YdXh YgIt.
Definition with_topics(a:mlstring*list rng) :=match FLOOKUP Yi(fst a)with None=>YbMK|Some(ps,(p,_))=>
match tier lean_rate rates Yii 200(List.combine(List.map fst ps) (snd a))p with None=>YbMK
|Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::YbMK else YbMK end end.
Definition log_rates:=with_topics(strlit "op_log",[(0,4)]).
Lemma with_topics_ok {F} root(start:state 64 F)a:
(forall f args out,rates f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)YbMK ->
List.Forall(Yfc lean_rate root start) (with_topics a).
Proof.
intros Ts Rs;unfold with_topics;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(tier _ _ _ _ _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in *;rewrite D in D';injection D' as <- <- <-.
refine(YaLx _ _ _ root start Ts _ 200%nat p _ n s Q Re M H _);[apply Yot|].
apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
Definition push_price:=Eval vm_compute in match Ynd log_rates lean_rate YcK7 Yc28 Qb00.small_ranges with Some n=>n|None=>0 end.
Lemma price_checked:Yg1(Ynd log_rates lean_rate YcK7 Yc28 Qb00.small_ranges)push_price=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition Ybzg:=Eval vm_compute in match Ynd log_rates lean_rate Ycbi copy_skip Qb7p.small_ranges with Some n=>n|None=>0 end.
Definition YbUY:=Eval vm_compute in match Ynd log_rates lean_rate Ycbi Yb0h Yexu with Some n=>n|None=>0 end.
Lemma Ylf9:Yg1(Ynd log_rates lean_rate Ycbi copy_skip Qb7p.small_ranges)Ybzg=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YhNw:Yg1(Ynd log_rates lean_rate Ycbi Yb0h Yexu)YbUY=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
End OpcodeFix.

Module CopyFix.
Import QcRc QceG Qb7o Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics.
Import NatE SubmissionModel Observations Ast GasLimit HostMemory Submission QG QN QT QQ.
Import QJ Qaj Qa1 Qbh.
Import Qgi Qgl.
Open Scope N_scope.
Import QJ QuR Qt9 Qyk Qnj Qa1 Qts QB9.
Import Qi2 words Q4e Q6A Qgi Qgl QLq Qazy QMo QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d Q3f Qb0O Qbs1 QPT QcoE Qb00 QbMl QbMm Qaj QcAs.
Import QbQ4 QbVG Qag QBq Qga QgS Qbh QY QcAv OpcodeFix.
Definition route_cost (op:N):=match Qbp.YfR(n2w op)(Yh guestFn_op_dispatch) with Some(k,_)=>k|None=>0 end.
Definition route_94:=Eval vm_compute in route_cost 94.
Definition route_55:=Eval vm_compute in route_cost 55.
Definition route_57:=Eval vm_compute in route_cost 57.
Definition route_62:=Eval vm_compute in route_cost 62.
Definition route_32:=Eval vm_compute in route_cost 32.
Theorem shallow_given skip ranges price(skips:List.forallb(listed skip)YaPL=true) (checked:Yg1(Ynd log_rates lean_rate Ycbi skip ranges)price=true):
Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>shallow_on skip QG.entry_call(set_clock k s0)lean_rate price).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ G(YaI _ _ YIk(YaI _ _ QbMf.done_pairs_hold QdVg.YjHO)))));intros input ctxt s0 k(D & H & Site & Ready & Meter)s t j At M Heap E W Nd(ev & rec & Fr & Gap & B).
assert(Mu:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
assert(Gm:List.Forall(Ycg YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|constructor;[apply leaf_given|constructor]]. }
assert(Mem:List.Forall(Ycg YU s)YawO).
{ constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(Qcog.Yc3l _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_divmod" _ _ _(Yfu _ _ _ _(Qabv.Ya7G _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_div" _ _ _(Yfu _ _ _ _(Qabv.YbiX _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_mod" _ _ _(Yfu _ _ _ _(QNT.YbiV _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_mulmod" _ _ _(Yfu _ _ _ _(QNT.YbiW _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_addmod" _ _ _(Yfu _ _ _ _(QNT.YbwG _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[intros ps p sh Dlook;exact(Yfu _ _ _ _(QaQR.Yacq _ ps p sh Dlook))|].
constructor;[intros ps p sh Dlook;exact(Yfu _ _ _ _(QaQR.zero_bound _ ps p sh Dlook))|constructor]. }
assert(Acc:List.Forall(Yfc lean_rate YU s)account_rates).
{ unfold account_rates;apply Yup;[exact(YmZ _ _ _ Gm)|apply Yot|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(HeapPrecompile.run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)). }
refine(proj2(YeUF YU s log_rates lean_rate Ycbi skip ranges price
(fun b I=>proj1(List.forallb_forall _ _)skips b I) (YhP _ _ checked)s t j(reached_root _ _)M Heap E W Nd _)).
intros e Re Push.
assert(Me:List.Forall(Ycg (Yh guestFn_op_dispatch) e)YawO)by exact(List.Forall_impl _(fun a=>YbZV YU s (Yh guestFn_op_dispatch) e a Re)Mem).
assert(Ge:List.Forall(Ycg (Yh guestFn_op_dispatch) e)extras)by exact(List.Forall_impl _(fun a=>YbZV YU s (Yh guestFn_op_dispatch) e a Re)Gm).
assert(Pr:List.Forall(Ycg (Yh guestFn_op_dispatch) e)Ya7z)by exact(proj2(List.Forall_app _ _ _)(conj Me(List.Forall_cons _ Push(List.Forall_nil _)))).
pose proof(push_fast_ok _ _ Pr)as FastOk.
pose proof(YeIX _ _ _ _ ev rec Mu M At E Fr Gap B Re Push Ye5K Ye5L Ye5J Ye5H Ye5I)as Costs.
assert(Begin:forall z,Yi2 s z ev rec ->Yx z=Yx s ->QbVH.YbQz z ev).
{ intros z Bz Eq;destruct(Meter s t At E ev(proj1(proj1(proj1(proj1 B)))))as(Al & Few).
assert(Em:memory z=memory s)by exact(f_equal fst Eq).
refine(QbVH.YiCi s z ev rec Bz(Yrs s z ev Al _)_);[rewrite Em;reflexivity|].
unfold spendable,Ybh,Yj in *;rewrite Em;exact Few. }
assert(Move:Ycg (Yh guestFn_op_dispatch) e(strlit "op_mcopy",102000000000)).
{ refine(selected_budget _ _ _ _ _ _(Yh guestFn_op_mcopy)_ ev rec Mu M At E Fr Gap B Yg3m _ _ Re _).
- exists route_94;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros z Z Bz Hit;exact(QcRf.move_work _ _ z ev rec Mu Fr Gap Bz Hit). }
assert(S55:Ycg (Yh guestFn_op_dispatch) e(strlit "op_calldatacopy",457000000)).
{ refine(QceI.YeRs _ _ _ _ _ _(Yh guestFn_op_calldatacopy)_ ev rec Mu M At E Fr Gap B QceI.selected_55 _ _ Re _).
- exists route_55;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros z Z Bz Eq Hit;exact(Qdfx.calldata_work _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S57:Ycg (Yh guestFn_op_dispatch) e(strlit "op_codecopy",457000000)).
{ refine(QceI.Yj9x _ _ _ _ _ _(Yh guestFn_op_codecopy)_ ev rec Mu M At E Fr Gap B Qb7s.Yg3k _ _ Re _).
- exists route_57;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros z Z Bz Eq Hit;exact(Qdfx.code_work _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S62:Ycg (Yh guestFn_op_dispatch) e(strlit "op_returndatacopy",354500000)).
{ refine(QceI.YeRs _ _ _ _ _ _(Yh guestFn_op_returndatacopy)_ ev rec Mu M At E Fr Gap B QcAu.Yg3l _ _ Re _).
- exists route_62;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros z Z Bz Eq Hit;exact(QbVH.returned_work _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit). }
assert(S32:Ycg (Yh guestFn_op_dispatch) e(strlit "op_keccak",1541680000)).
{ refine(QceI.YeRs _ _ _ _ _ _(Yh guestFn_op_keccak)_ ev rec Mu M At E Fr Gap B QceI.Yk49 _ _ Re _).
- exists route_32;match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end.
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros z Z Bz Eq Hit;exact(QdVf.Yi06 _ _ _ _ z ev rec Mu Fr Gap Bz(Begin z Bz Eq)Hit Z Push). }
split;[unfold Ycbi;apply List.Forall_app;split;[exact FastOk|apply List.Forall_app;split;[unfold Yhpl;repeat(constructor;[assumption|]);constructor|apply List.Forall_app;auto]]|].
unfold log_rates;apply with_topics_ok;[exact(YcBs _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|].
unfold YbMK;apply Yup;[exact(YcBs _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|apply Yot|].
exact(List.Forall_impl _(fun a=>YeVB lean_rate YU s (Yh guestFn_op_dispatch) e a Re)Acc).
Qed.
Lemma Yiau:List.forallb(listed copy_skip)YaPL=true. Proof. match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end. Qed.
Lemma Yi0R:List.forallb(listed Yb0h)YaPL=true. Proof. match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end. Qed.
Theorem Yg84:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>shallow_on copy_skip QG.entry_call(set_clock k s0)lean_rate Ybzg).
Proof. exact(shallow_given copy_skip Qb7p.small_ranges Ybzg Yiau Ylf9). Qed.
Theorem Yi0O:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>shallow_on Yb0h QG.entry_call(set_clock k s0)lean_rate YbUY).
Proof. exact(shallow_given Yb0h Yexu YbUY Yi0R YhNw). Qed.
End CopyFix.

Module PushFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QG QN QT QQ QJ Qaj.
Import Qa1 Qgi Qgl.

Open Scope N_scope.
Import QJ QuR Qt9 Qyk Qnj Qa1 Qts QB9.
Import Qi2 words Q4e Q6A Qgi Qgl QLq Qazy QMo QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import Q1d Q3f Qb0O Qbs1 QPT QcoE Qb00 QbMl QbMm Qaj QcAs QbQ4.
Import QcRh OpcodeFix.
Theorem shallow_given skip ranges price(skips:List.forallb(listed skip)YaPL=true) (checked:Yg1(Ynd log_rates lean_rate YcK7 skip ranges)price=true):
Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>shallow_on skip QG.entry_call(set_clock k s0)lean_rate price).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ G(YaI _ _ YIk QbMf.done_pairs_hold))));intros input ctxt s0 k(D & H & Site & Ready)s t j At M Heap E W Nd(ev & rec & Fr & Gap & B).
assert(Mu:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
assert(Gm:List.Forall(Ycg YU s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|constructor;[apply leaf_given|constructor]]. }
assert(Mem:List.Forall(Ycg YU s)YawO).
{ constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(Qcog.Yc3l _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_divmod" _ _ _(Yfu _ _ _ _(Qabv.Ya7G _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_div" _ _ _(Yfu _ _ _ _(Qabv.YbiX _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_mod" _ _ _(Yfu _ _ _ _(QNT.YbiV _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_mulmod" _ _ _(Yfu _ _ _ _(QNT.YbiW _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[refine(YhB _ _ "u256_addmod" _ _ _(Yfu _ _ _ _(QNT.YbwG _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
constructor;[intros ps p sh Dlook;exact(Yfu _ _ _ _(QaQR.Yacq _ ps p sh Dlook))|].
constructor;[intros ps p sh Dlook;exact(Yfu _ _ _ _(QaQR.zero_bound _ ps p sh Dlook))|constructor]. }
assert(Acc:List.Forall(Yfc lean_rate YU s)account_rates).
{ unfold account_rates;apply Yup;[exact(YmZ _ _ _ Gm)|apply Yot|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(HeapPrecompile.run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)). }
refine(proj2(YeUF YU s log_rates lean_rate YcK7 skip ranges price
(fun b I=>proj1(List.forallb_forall _ _)skips b I) (YhP _ _ checked)s t j(reached_root _ _)M Heap E W Nd _)).
intros e Re Push.
assert(Me:List.Forall(Ycg (Yh guestFn_op_dispatch) e)YawO)by exact(List.Forall_impl _(fun a=>YbZV YU s (Yh guestFn_op_dispatch) e a Re)Mem).
assert(Ge:List.Forall(Ycg (Yh guestFn_op_dispatch) e)extras)by exact(List.Forall_impl _(fun a=>YbZV YU s (Yh guestFn_op_dispatch) e a Re)Gm).
assert(Pr:List.Forall(Ycg (Yh guestFn_op_dispatch) e)Ya7z)by exact(proj2(List.Forall_app _ _ _)(conj Me(List.Forall_cons _ Push(List.Forall_nil _)))).
pose proof(push_fast_ok _ _ Pr)as FastOk.
pose proof(YeIX _ _ _ _ ev rec Mu M At E Fr Gap B Re Push Ye5K Ye5L Ye5J Ye5H Ye5I)as Costs.
split;[unfold YcK7;apply List.Forall_app;split;[exact FastOk|apply List.Forall_app;auto]|].
unfold log_rates;apply with_topics_ok;[exact(YcBs _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|].
unfold YbMK;apply Yup;[exact(YcBs _ _ _(proj2(List.Forall_app _ _ _)(conj Pr FastOk)))|apply Yot|].
exact(List.Forall_impl _(fun a=>YeVB lean_rate YU s (Yh guestFn_op_dispatch) e a Re)Acc).
Qed.
Lemma skips_again:List.forallb(listed Yc28)YaPL=true. Proof. match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end. Qed.
Theorem cheap_rounds:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>shallow_on Yc28 QG.entry_call(set_clock k s0)lean_rate push_price).
Proof. exact(shallow_given Yc28 Qb00.small_ranges push_price skips_again price_checked). Qed.
End PushFix.

Module TraceFix.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps.
Import SourceSemantics Ast Qdx QaH Qay QN.
Import Qi2 Qnj Q7O.
Import QQ Qqg Qh4 QJ.
Import alist Qts QbQQ QbVy.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YPa T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
Definition bound f args x(l:renv):renv:=match T f(List.map(range l)args)with Some(_,ret)=>setr x ret l|None=>rdrop x l end.
Fixpoint trace fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
| Dec x _ e q=>plus(Some(YI p)) (trace fuel(setr x(YeMU l e)l)q)
| Seq a b=>plus(Some 1) (plus(flat_at l a) (trace fuel(behind a l)b))
| DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(match args with[e]=>if andb(Yic f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else trace fuel(bound f args x l)q
|_=>trace fuel(bound f args x l)q end))else None
| _=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YHg root start f args out.
Hypothesis Xs:YPt root start X.
Theorem Yd2l fuel:forall p l n(s:state 64 F),trace fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yga C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yga C s q m).
{ intros q m Qm Rq;destruct(Yaak T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YMS C s q m Ok M H B). }
destruct p;cbn[trace]in Q;try exact(Fl _ _ Q Re).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(YjS1 s l K _ v V)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YP _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with |-Yga C s(DecCall y sh f args ?q)_=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qdx.YbV(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as <-;
pose proof En as(vs & V & L & _);rewrite(proj1 M)in L;
exact(proj1(Yabj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];
assert(Pl:trace fuel(bound f args y l)q=Some b ->Yga C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply(YhEB C(fun v=>forall n0 ret,T f(List.map(range l)args)=Some(n0,ret) ->ranged ret v));[exact M|exact H|exact Cal|exact Fo| |];
[intros body ls rt v z En E n0 ret Tq;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L;
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];
exact(proj2(Yabj root start T Ts _ _ n0 ret _ vs body ls rt s l _ z j Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E ltac:(discriminate)J)v eq_refl)
|intros en Step Me He Oth(v & Lk & Rg);refine(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He _);unfold bound;
destruct(T f _)as[[n0 ret]|];[|exact(other_locals l y s en K Oth)];
intros z c u A V;unfold setr in A;cbn[rassoc]in A;destruct(YfA z y)as[->|Dz];
[injection A as <-;rewrite Lk in V;injection V as <-;exact(Rg n0 ret eq_refl)|exact(other_locals l y s en K Oth z c u A V)]]|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Yic ?f _=_=>destruct(YfA f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
apply(QIB.at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+ intros body ls rt v z En E;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as <-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w & ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(QIB.alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+ intros en Step Me He Oth;destruct(Yaak T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YMS C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End TraceFix.

Module ModexpFix.
Import Base Classical string mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations Ast.
Import GasLimit HostMemory Submission QT.
Import QvI.
Import QuR Qt9 Qnj.
Import Qts words.
Import QNZ ListNotations.
Import QbVy list extra alist finite_map Qb65 HeapPrecompile TraceFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Local Opaque trace base_rows digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Theorem modexp_short_holds:Yfc lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(Yd2l lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End ModexpFix.

Module BlakeFix.
Import Base Classical string mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations Ast.
Import GasLimit HostMemory Submission QT.
Import QvI.
Import QuR Qt9 Qnj.
Import Qts words.
Import QNZ ListNotations QbVy list extra.
Import alist finite_map Qb66 HeapPrecompile TraceFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition blake_quote:=trace lean_rate base_rows no_loops 100[] (Yh guestFn_pre_blake2f).
Definition blake_short:N:=Eval vm_compute in match blake_quote with Some n=>n|None=>0 end.
Lemma blake_checked:blake_quote=Some blake_short.
Proof. vm_cast_no_check(eq_refl(Some blake_short)). Qed.
Local Opaque trace base_rows digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Theorem blake_short_holds:Yfc lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(Yd2l lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End BlakeFix.

Module PreFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QaH Qay QN.
Import QQ.
Import QvI.
Import QJ.
Import QuR Qt9 Qnj.
Import Qts Qh4 words.
Import QamD Qawg QaWw QNZ Qam6 ListNotations QbVz HeapPrecompile.
Open Scope N_scope.
Open Scope hol_string_scope.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition few_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],QczY.tight_wrapper_price)).
Definition rates:=few_row::(strlit "pre_modexp",([],ModexpFix.modexp_short))::(strlit "pre_blake2f",([],BlakeFix.blake_short))::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with
|Seq a b=>lift2 YbkR(choose a) (choose b)
|If _ a b=>option_map(Yazy(YI p)) (lift2 Ybgn(choose a) (choose b))
|_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition few_pre:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Lemma checked:quote=Some few_pre.
Proof. vm_cast_no_check(eq_refl(Some few_pre)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Definition pairs_funded:Prop:=blue_funded root start /\ forall s,reached root start Yqe s ->mapped s ->frame_values s.
Lemma atom_ok:List.Forall(Yfc lean_rate root start)rates ->
forall p o,atom p=Some o ->YWI lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as <-.
assert(P:Ych lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(Yb5K lean_rate root start p n L P)|exact(Yb5L lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(Yfc lean_rate root start)rates ->
forall p o,choose p=Some o ->YWI lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(Yb5n lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(Yb5m lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem few_precompile_paid:pairs_funded ->Ych lean_rate root start run_body few_pre.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite <-Q;refine(Yb5o lean_rate root start _ _(choose_ok _ _ _ E)).
unfold rates;constructor;[refine(row_from root start _ _ _ pair_decl _);intros s Re M H;exact(YMS lean_rate s _ _ pair_floor M H(QczY.tight_pairs_work root start s Re M(V s Re M)))|].
constructor;[exact(ModexpFix.modexp_short_holds root start Given)|].
constructor;[exact(BlakeFix.blake_short_holds root start Given)|].
exact(grown_hold root start Given B).
Qed.
End Prices.
End PreFix.

Module DryPreFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QaH Qay QN.
Import QQ.
Import QvI.
Import QJ.
Import QuR Qt9 Qnj.
Import Qts Qh4 words.
Import QamD QaWw QNZ ListNotations QbVz HeapPrecompile.
Open Scope N_scope.
Open Scope hol_string_scope.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition YiyD:YeT:=(strlit "pre_alt_bn128_pairing_check",([],QaIC.Y8w)).
Definition rates:=YiyD::(strlit "pre_modexp",([],ModexpFix.modexp_short))::(strlit "pre_blake2f",([],BlakeFix.blake_short))::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with
|Seq a b=>lift2 YbkR(choose a) (choose b)
|If _ a b=>option_map(Yazy(YI p)) (lift2 Ybgn(choose a) (choose b))
|_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition YclF:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Lemma checked:quote=Some YclF.
Proof. vm_cast_no_check(eq_refl(Some YclF)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Definition YgBn:Prop:=blue_funded root start /\ forall s,reached root start Yqe s ->mapped s ->Qde4.YepW s.
Lemma atom_ok:List.Forall(Yfc lean_rate root start)rates ->
forall p o,atom p=Some o ->YWI lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as <-.
assert(P:Ych lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(Yb5K lean_rate root start p n L P)|exact(Yb5L lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(Yfc lean_rate root start)rates ->
forall p o,choose p=Some o ->YWI lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(Yb5n lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(Yb5m lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem YiyB:YgBn ->Ych lean_rate root start run_body YclF.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite <-Q;refine(Yb5o lean_rate root start _ _(choose_ok _ _ _ E)).
unfold rates;constructor;[refine(row_from root start _ _ _ pair_decl _);intros s Re M H;exact(YMS lean_rate s _ _ pair_floor M H(Qde4.YiyF root start s Re M(V s Re M)))|].
constructor;[exact(ModexpFix.modexp_short_holds root start Given)|].
constructor;[exact(BlakeFix.blake_short_holds root start Given)|].
exact(grown_hold root start Given B).
Qed.
End Prices.
End DryPreFix.

Module CopyLive.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map list.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx QaH QdG Qay QN.
Import Qi2 QoY Qnj.
Import Q7O.
Import QQ Qqg.
Import QiJ Qh4 QRM QJ Qcu.
Import alist.
Import Qts.
Import QIB QxZ QDW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma Yd9T s p q a b:mapped s ->has_heap s ->floor_ok p=true ->Qdx.YbV s p a ->
(forall u,evaluate(p,s)=(None,u) ->room u+56<=room s) ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->YhV C u q b) ->YhV C s(Seq p q) (1+(a+(b-C*56))).
Proof.
intros M H Ok P Less Q r t k E Nt W A;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(P _ _ _ L Nt J)as Le;injection W as <-.
destruct(Yip p s u _ Ok M H L(Ydhz _ A))as(U & Y);split;[change(1+j+C*room u<=1+(a+(b-C*56))+C*room s);nia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X.
destruct(Yip p s u _ Ok M H L eq_refl)as(_ & Hu);pose proof(Less u eq_refl)as Lt.
destruct(Q u eq_refl Hu _ _ _ E Nt Hw A)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+C*room t<=1+(a+(b-C*56))+C*room s);nia|exact Y2].
Qed.
(* In [if ... then return ... else skip] only the skip arm reaches
   the suffix. The failed-deployment nonce update never precedes the
   successful-deployment update on the same execution. *)
Definition early (l:renv)(p:prog 64):bool:=match p with
 | If _ a panLang.Skip=>gone l a | _=>false end.
Definition serial l p (a b:N):=if early l p then N.max a (YI p+1+b) else a+b.
Definition pair_cost l p (a b:option N):=match a,b with
 | Some x,Some y=>Some(serial l p x y)|_,_=>None end.
Lemma pair_ok l p a b n:pair_cost l p a b=Some n ->
 exists x y,a=Some x /\ b=Some y /\ n=serial l p x y.
Proof. destruct a as[x|],b as[y|];try discriminate;intros[= <-];exists x,y;auto. Qed.
Lemma fallthrough l p s u j:early l p=true ->knows s l ->
 evaluate(p,s)=(None,u) ->source_work YI p s=Some j ->s=u /\ j=YI p+1.
Proof.
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate.
destruct p2;try discriminate;intros G K E W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as ->.
  injection W as <-;split;reflexivity.
- exact(False_rect _ (Ya4F p1 l s u G K E)).
Qed.
Lemma serial_paid l s p q a b:knows s l ->YhV C s p a ->
 (forall u,evaluate(p,s)=(None,u) ->has_heap u ->YhV C u q b) ->
 YhV C s(Seq p q)(1+serial l p a b).
Proof.
intros K Ps Q;unfold serial;destruct(early l p)eqn:G;[|exact(YAA C s p q a b Ps Q)].
intros r t k E Nt W A;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J A)as(X & Y);injection W as <-.
split;[change(1+j+C*room u<=1+N.max a(YI p+1+b)+C*room s);lia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J eq_refl)as(X & Y).
destruct(Q u eq_refl Y _ _ _ E Nt Hw A)as(X2 & Y2).
destruct(fallthrough l p s u j G K L J)as[Eq Cost].
injection W as <-;split;[change(1+(j+h)+C*room t<=1+N.max a(YI p+1+b)+C*room s);rewrite Eq;lia|exact Y2].
Qed.
End Rules.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list YeT.
Variable R:list YeT.
Fixpoint lwalk fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match(if lethal p then Some 0 else if special(Ycfu::R)p then match p with
| Seq a b=>if Yaay a then plus(Some 1) (plus(YPa T X l a) (option_map(fun n=>n-C*56) (lwalk fuel(stay a l)b)))else plus(Some 1) (pair_cost l a(lwalk fuel l a) (if gone l a then Some 0 else lwalk fuel(behind a l)b))
| If e a b=>let g:=flat(range l e)in plus(Some(YI p)) (if snd g=?0 then lwalk fuel(refine e false l)b else if 1<=?fst g then lwalk fuel(refine e true l)a else
match lwalk fuel(refine e true l)a,lwalk fuel(refine e false l)b with Some x,Some y=>Some(N.max x y)|_,_=>None end)
| Dec x _ e q=>plus(Some(YI p)) (if Yic x(strlit "klen")then match lwalk fuel(setr x(0,0)l)q,lwalk fuel(setr x(1,18446744073709551615)l)q with Some a,Some b=>Some(N.max a b)|_,_=>None end else lwalk fuel(setr x(range l e)l)q)
| DecCall x sh f args q=>plus(Some(YI p)) (match Ydb R f(List.map(range l)args)with Some n=>plus(Some n) (lwalk fuel(rdrop x l)q)|None=>
if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (lwalk fuel(rdrop x l)q))else None end)
| panLang.Call kind f args=>if negb(Ybra kind)then walk C T X P fuel l p else if YhO p then plus(Some(YI p)) (plus(Ydb R f(List.map(range l)args)) (match kind with Some(_,Some(_,(_,h)))=>lwalk fuel[]h|_=>Some 0 end))else None
| _=>YPa T X l p end else YPa T X l p)with Some n=>Some n|None=>YPa T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YHg root start f args out.
Hypothesis Xs:YPt root start X.
Local Abbreviation Yfp:=(QDW.Yfp C root start).

Hypothesis Ps:List.Forall(Yfc C root start)P.
Hypothesis Rs:List.Forall Yfp R.
Lemma Ybkl f es n vs body ls sh(s:state 64 F)l:Ydb R f(List.map(range l)es)=Some n ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->has_heap s ->knows s l ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->YhV C(set_locals ls(dec_clock s))body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as <- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as[|[g[pats k]]r Hd Hr IH];cbn[Ydb]in Q;[discriminate Q|].
destruct(YfA f g)as[->|Df];cbn[andb]in Q;[|exact(IH Hr Q)].
destruct(Qnj.fits _ pats)eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D(set_locals _(dec_clock s))vs Rb M H eq_refl Shp(fits_sound _ _ _ Ft A)).
Qed.
Lemma YeEL l p n(s:state 64 F):YPa T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YhV C s p n.
Proof. intros Q Re M H K;destruct(Yaak T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(YW6 C s p n Fl M H B). Qed.
Theorem YJW fuel:forall p l n(s:state 64 F),lwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->YhV C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn[lwalk]in Q].
lazymatch type of Q with(match ?w with Some _=>_|None=>_ end)=_=>destruct w as[m0|]eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(YeEL l p n s Q Re M H K)]end.
destruct(lethal p)eqn:Le.
{ injection Q as <-;destruct p;try discriminate Le;apply Yd9X;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special(Ycfu::R)p)eqn:Sp;[|exact(YeEL l p n s Q Re M H K)].
clear Sp;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(YeEL l _ n s Q Re M H K).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ybno;intros v V Shp.
  pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))as Edge.
  destruct(Yic y(strlit "klen"))in Q.
  2:{ exact(IH _ _ _ _ Q Edge M H(knows_set s l _ _ v K(range_sound s l K _ v V))). }
  destruct(lwalk fuel(setr y(0,0)l)p)as[a|]eqn:Qa in Q;[|discriminate Q].
  destruct(lwalk fuel(setr y(1,18446744073709551615)l)p)as[b|]eqn:Qb in Q;[|discriminate Q].
  injection Q as <-.
  assert(Cover:ranged(0,0)v \/ ranged(1,18446744073709551615)v).
  { destruct v as[[w]| |];[|left;exact Logic.I|left;exact Logic.I].
    pose proof(w2n_lt w)as W;change(w2n w<18446744073709551616)in W.
    change((0<=w2n w /\ w2n w<=0) \/ (1<=w2n w /\ w2n w<=18446744073709551615));lia. }
  destruct Cover as[R0|R1].
  + exact(YBy C _ _ _ _(IH _ _ _ _ Qa Edge M H(knows_set s l _ _ v K R0))(N.le_max_l _ _)).
  + exact(YBy C _ _ _ _(IH _ _ _ _ Qb Edge M H(knows_set s l _ _ v K R1))(N.le_max_r _ _)).
- destruct(Yaay p1)eqn:Cp;apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->).
+ apply Ykq in Q as(a & b & Qa & Qb & ->).
destruct(lwalk fuel _ p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
destruct(Yaak T X root start Ts Xs l p1 a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K)as[B Fl].
apply Yd9T;[exact M|exact H|exact Fl|exact B|intros u E;exact(CopyPaid.copy_room s u p1 Cp M H E)|intros u E Hu].
exact(IH _ _ _ _ Qc(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YP _ _ _ _ E M)Hu(YbtB p1 l s u K E)).
+ apply pair_ok in Q as(a & b & Qa & Qb & ->).
apply serial_paid;[exact K|exact(IH _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(Ya4F p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E)) (YP _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply YbTE;intros w V.
pose proof(range_sound s l K _ _ V)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run _ _ _ s w V))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in *.
+ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(N.eqb_spec(snd(flat(range l e)))0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(lwalk fuel _ p1)as[a|];[|discriminate Q];destruct(lwalk fuel _ p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-.
exact(YBy C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+ assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(N.leb_spec 1(fst(flat(range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(lwalk fuel _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(lwalk fuel _ p2)as[b|];[|discriminate Q];injection Q as <-.
exact(YBy C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(Ybra kind)eqn:Hk;cbn[negb]in Q;[|exact(Ybnp C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
apply alive_call;[exact M| |exact Pure| |].
+ intros body ls rt En;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
exact(Ybkl _ _ a vs body ls rt s l Qa(reached_child _ _ _ _ _ _ Re(called_run _ _ _ s body ls rt En))M H K V L).
+ intros dst tag key hd ->;cbn[Ybra]in Hk;destruct(YfA tag evm_tag);[assumption|discriminate Hk].
+ intros dst tag key hd en -> Step Me He;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(knows_none _ en)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->).
assert(Cont:forall b,lwalk fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YhV C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ydb R _ _)as[a0|]eqn:Rt.
+ apply Ykq in Q as(a & b & [= <-] & Qb & ->);apply Y7f;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
exact(Ybkl _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V L).
+ destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply Ykq in Q as(a & b & Qa & Qb & ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as <-.
destruct(lwalk fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
apply YaiD;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
* intros body ls rt En r t k E Nt W;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
exact(proj1(Yabj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W)).
* intros body ls rt v z En E Fr;unfold gap_of.
destruct(YfA f alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs & V & L & _);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as <-;
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
 
Local Opaque lwalk.
Definition YeLa fuel(a:mlstring*list rng):list YeT:=match FLOOKUP Yi(fst a)with None=>R|Some(ps,(p,_))=>match lwalk fuel(List.combine(List.map fst ps) (snd a))p with None=>R
| Some n=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,n))::R else R end end.
Lemma YjMj fuel a:List.Forall Yfp(YeLa fuel a).
Proof.
unfold YeLa;destruct(FLOOKUP Yi(fst a))as[[ps[p sh]]|]eqn:D;[|exact Rs].
destruct(lwalk fuel _ p)as[n|]eqn:Q;[|exact Rs];destruct(andb _ _)eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn[fst snd]in *;rewrite D in D';injection D' as <- <- <-.
refine(YJW fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition Yko C T X P fuel l R:list YeT:=List.fold_left(fun R a=>YeLa C T X P R fuel a)l R.
Lemma YCb {F:Type} root(start:state 64 F)C T X P fuel l:(forall f args out,T f args=Some out ->YHg root start f args out) ->YPt root start X ->List.Forall(Yfc C root start)P ->
forall R,List.Forall(Yfp C root start)R ->List.Forall(Yfp C root start) (Yko C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as[|a l IH];intros R E;[exact E|unfold Yko in *;cbn[List.fold_left];apply IH;exact(YjMj C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End CopyLive.

Module CompareFix.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map list.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaH Qay QT QN Qb3.
Import Qi2 QoY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qyy.
Definition fast_Ybuz:N:=700.
Definition fast_YaIv:N:=15.
Definition fast_YanV(size:N):N:=fast_Ybuz+fast_YaIv*N.min size YjN.
Definition fast_YiCV(h:N) (d s n:word 64) (l:env) (_:world) (a:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "a",ValWord d);(strlit "b",ValWord s);(strlit "n",ValWord n)] /\
(inside d(w2n c) /\w2n c<=w2n n) /\a<=h+fast_YaIv*w2n c.

Ltac fast_to_bound:=try match goal with |- _ _ _(after _ _)=>match goal with Hr:forall v w' k,_ ->_ |- _=>apply Hr end |Hx:forall k,_ ->?K k |- ?K _=>apply Hx end.
Ltac fast_equal_bound:=fast_to_bound;unfold after in *;match goal with I:inside ?d(w2n ?c),L:w2n ?c<=w2n ?n,A:_<=_+fast_YaIv*w2n ?c |- _<=fast_YanV(w2n ?n)=>
pose proof(Y70 d _ I);unfold fast_YanV,fast_Ybuz,fast_YaIv,YjN in *;lia end.
Ltac fast_equal_loop h d s n:=apply(YfE(fast_YiCV h d s n));
[first[eexists;split;[reflexivity|split;[split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]|unfold after in *;unfold fast_YaIv in *;first[lia|change(w2n(n2w 0:word 64))with 0;lia]]]]
|intros ? ? ? (?c & -> & (?In & ?Le) & ?Co);reduce;split;[fast_equal_bound|split;intro]].
Ltac fast_equal_next:=match goal with G:(if word_cmp asm.NotLower ?n(?c+n2w ?z)%w then _ else _)<>_,E:w2n(?c+n2w ?z)%w=_,I:inside ?d(w2n ?c+?z),Co:_<=_+_*_ |- _=>
eexists;split;[reflexivity|split;[split;[rewrite E;exact I|rewrite E;exact(Yc60 n c z E G)]|rewrite E;unfold after,fast_YaIv in *;lia]]end.
Ltac fast_equal_round:=walk;try solve[fast_equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_ |- _=>apply Hr;fast_equal_bound end];
match goal with I:inside ?d(w2n ?c) |- _=>
first[match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w |- _=>destruct(YbcZ d c 24 32 I eq_refl eq_refl A B)as[?In' ?E']end
|match goal with A:YA6(d+c)%w,B:YA6(d+(c+n2w 7))%w |- _=>destruct(copy_step d c 7 8 I eq_refl eq_refl A B)as[?In' ?E']end
|match goal with A:ordinaryDomain(d+c)%w |- _=>destruct(YbcZ d c 0 8 I eq_refl eq_refl A)as[?In' ?E'];[rewrite(proj1 WORD_ADD_0);exact A|]end]end;fast_equal_next.
(* The 8-byte loop spends at most 120 per iteration. On exiting,
   keep ten extra steps per remaining byte, at most seven bytes. *)
Lemma tail_size (d c n:word 64):inside d(w2n c) ->
(if word_cmp asm.NotLower n(c+n2w 8)%w then n2w 1 else n2w 0:word 64)=n2w 0 ->
w2n n<=w2n c+7.
Proof.
intros I G;apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G.
destruct(N.ltb_spec(w2n n)(w2n(c+n2w 8)%w))as[L|L];[|discriminate G].
pose proof(Y70 d _ I)as U;unfold YjN in U.
rewrite sum_value in L by(change(w2n(n2w 8:word 64))with 8;unfold wrap;lia).
change(w2n(n2w 8:word 64))with 8 in L;lia.
Qed.
Definition tail_inv (d s n:word 64) (l:env) (_:world) (a:N):Prop:=exists c,
l=[(strlit "i",ValWord c);(strlit "a",ValWord d);(strlit "b",ValWord s);(strlit "n",ValWord n)] /\
(inside d(w2n c) /\w2n c<=w2n n) /\
a+10*(w2n n-w2n c)<=220+fast_YaIv*w2n c.
Ltac fast_equal_last d s n:=
match goal with I:inside d(w2n ?c),G:(if word_cmp asm.NotLower n(?c+n2w 8)%w then _ else _)=_ |- _=>
pose proof(tail_size d c n I G)end;
apply(YfE(tail_inv d s n));
[eexists;split;[reflexivity|split;[split;assumption|unfold after,fast_YaIv in *;lia]]
|intros ? ? ? (?c & -> & (?In & ?Le) & ?Co);reduce;split;[fast_equal_bound|split;intro]];
[walk;try solve[fast_equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_ |- _=>apply Hr;fast_equal_bound end];
match goal with A:YA6(d+?c)%w,G:_<>_,In:inside d(w2n ?c),Co:_<=_+_*_ |- _=>
destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];
apply Yv4 in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_lt in G;
eexists;split;[reflexivity|rewrite E';split;[split;[exact In'|lia]|unfold after,fast_YaIv in *;lia]]end
|walk;try solve[fast_equal_bound];match goal with Hr:forall v w' k,_ ->_ |- _=>apply Hr;fast_equal_bound end].
Theorem fast_YcXP a b n w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=fast_YanV(w2n n) ->kx k) ->(forall v w' k,k<=fast_YanV(w2n n) ->kr v w' k) ->
goes[]30(Yh guestFn_memeq) [(strlit "a",ValWord a);(strlit "b",ValWord b);(strlit "n",ValWord n)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold guestFn_memeq.
open_step. walk.

all:try solve[apply Hx;unfold after,fast_YanV,fast_Ybuz;lia]. all:try solve[apply Hr;unfold after,fast_YanV,fast_Ybuz;lia].
- fast_equal_loop 100 a b n;[fast_equal_round|].
fast_equal_loop 110 a b n;[fast_equal_round|].
fast_equal_loop 120 a b n;[fast_equal_round|].
fast_equal_last a b n.
- fast_equal_loop 120 a b n;[fast_equal_round|].
fast_equal_last a b n.
Qed.
Definition fast_Ya6i:N:=fast_YanV YjN.
Lemma fast_YjEB n:fast_YanV n<=fast_Ya6i.
Proof. unfold fast_Ya6i,fast_YanV,fast_YaIv;lia. Qed.
Ltac fast_close_paid:=unfold after,fast_Ya6i,fast_YanV,fast_Ybuz,fast_YaIv,YjN;lia.
Theorem fast_YbJ6 {F}:@Ycm F YI(Yh guestFn_memeq)fast_Ya6i.
Proof.
refine(Yta F[]30 _[strlit "a";strlit "b";strlit "n"]_ specs_nil _).
intros vs w L;destruct vs as[|a[|b[|n[|? ?]]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[destruct n as[[n]|?|? ?];
[refine(fast_YcXP a b n w _ _ _ _);[intros k H|intros _ _ k H];exact(N.le_trans _ _ _ H(fast_YjEB(w2n n)))| |]| |]| |].
all:unfold guestFn_memeq;repeat first[progress walk|dead_loop];try fast_close_paid.
Qed.

End CompareFix.

Module LeafFix.
Import Base.
Import words.
Import lemmas.
Import finite_map list.
Import list.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.

Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN QoM.
Import Qwm.

Local Opaque Yi guestAst.
Import QaZw.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.
Import QfX.
Import Qay Qa5 Qxv.
Import Qbbx Qaj.
Import Parameters.
Import Q2H Qb3 Qdn.
Import pan_globalsProof.
Import Qea.
Definition base_of {F}(s:state 64 F):N:=
 match FLOOKUP(locals s)(strlit "nodes")with Some(panSem.Val(panSem.Word b))=>w2n b|_=>0 end.
Definition slot {F}(s:state 64 F)(a:word 64):Prop:=
 w2n a mod 32=(base_of s+24)mod 32.
Definition child_exp(k:N):exp 64:=YGC(strlit "n")(n2w k).
Lemma slot_mod (x i:word 64) k:k<32 ->
 w2n(YbJ x i(n2w k))mod 32=(w2n x+k)mod 32.
Proof.
intro K;unfold YbJ.
pose proof(Qyy.Yat4 x(i*n2w 32+n2w k)%w)as A.
pose proof(Qyy.Yat4(i*n2w 32)%w(n2w k))as B.
rewrite(Qyy.Y1m k ltac:(unfold Qyy.wrap;lia))in B.
assert(C:w2n(i*n2w 32)%w=(w2n i*32)mod Qyy.wrap).
{ unfold word_mul;rewrite w2n_n2w;reflexivity. }
pose proof(N.div_mod(w2n i*32)Qyy.wrap ltac:(discriminate))as D.
rewrite <-C in D.
set(q:=(w2n i*32)/Qyy.wrap)in D.
unfold Qyy.wrap in *.
assert(E:exists v,w2n(x+(i*n2w 32+n2w k))%w+v*32=w2n x+k+w2n i*32).
{ destruct A as[A|A],B as[B|B].
- exists(576460752303423488*q);lia.
- exists(576460752303423488*(q+1));lia.
- exists(576460752303423488*(q+1));lia.
- exists(576460752303423488*(q+2));lia. }
destruct E as(v & E);apply(f_equal(fun z=>z mod 32))in E;cbn beta in E.
rewrite !N.Div0.mod_add in E;exact E.
Qed.
Local Opaque evaluate Yi guestAst.
Definition fork_test:exp 64:=
 match leaf_body with Dec _ _ _(Seq _(If g _ _))=>g|_=>panLang.Const(n2w 0)end.
Definition picked {F}(s:state 64 F)(a:word 64):word 64:=
 match eval(set_var(strlit "b")(panSem.Val(memory s a))s)fork_test with
 | Some(panSem.Val(panSem.Word w))=>(a-n2w(if negb(bool_decide(w=n2w 0))then 16 else 8))%w
 | _=>a end.
Lemma pick_clock {F}(s:state 64 F)k a:picked(set_clock k s)a=picked s a.
Proof.
unfold picked.
change(set_var(strlit "b")(panSem.Val(memory(set_clock k s)a))(set_clock k s))
 with(set_clock k(set_var(strlit "b")(panSem.Val(memory s a))s)).
rewrite eval_set_clock;reflexivity.
Qed.
Lemma pick_n {F}(s:state 64 F)v a:picked(set_var(strlit "n")v s)a=picked s a.
Proof.
unfold picked,fork_test,leaf_body,Yh,guestFn_htab_find_leaf.
cbn[panLang.body eval extra.OPT_MMAP lookup_kvar set_var set_locals locals memory].
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma back_offset x i (k d:N):k+d=24 -> (YbJ x i(n2w 24)-n2w d)%w=YbJ x i(n2w k).
Proof.
intro E;unfold YbJ.
rewrite <-E,<-word_add_n2w,!WORD_ADD_ASSOC,WORD_ADD_SUB;reflexivity.
Qed.
Lemma loaded {F}(s t:state 64 F)r e a:
 eval s e=Some(ValWord a) ->
 evaluate(Assign Local(strlit "n")(panLang.Load One e),s)=(r,t) ->
 YmW r=true ->t=set_var(strlit "n")(panSem.Val(memory s a))s.
Proof.
intro V;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite V.
cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|intros[= <- <-];discriminate].
destruct(is_valid_value _ _ _ _);intros[= <- <-] A;try discriminate A;reflexivity.
Qed.
Lemma fork_value {F}(s:state 64 F)v r t:
 eval s(panLang.Load One(child_exp 24))=Some v ->
 let u:=set_var(strlit "b")v s in
 evaluate(If fork_test(Assign Local(strlit "n")(panLang.Load One(child_exp 8)))
   (Assign Local(strlit "n")(panLang.Load One(child_exp 16))),u)=(r,t) ->
 YmW r=true ->exists a,memaddrs s a /\slot s a /\
 t=set_var(strlit "n")(panSem.Val(memory s(picked s a)))u.
Proof.
intros V u E A.
destruct(FLOOKUP(locals s)(strlit "nodes"))as[[[x]|xs|nx fs]|]eqn:X;
destruct(FLOOKUP(locals s)(strlit "n"))as[[[i]|ys|ny gs]|]eqn:I;
try solve[unfold child_exp,YGC in V;cbn[eval lookup_kvar extra.OPT_MMAP]in V;rewrite X,?I in V;discriminate V].
unfold child_exp in V;cbn[eval]in V;rewrite(YBj s _ x i _ X I)in V.
cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)as[D|]in V;[|discriminate V].
injection V as B.
exists(YbJ x i(n2w 24));split;[exact D|split].
{ unfold slot,base_of;rewrite X;apply slot_mod;lia. }
assert(Xu:QU.Ya u(strlit "nodes")x)by(unfold u,QU.Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Iu:QU.Ya u(strlit "n")i)by(unfold u,QU.Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
unfold picked;rewrite B;fold u.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u fork_test)as[[[w]|fs|nm fs]|]eqn:G in E;try solve[injection E as <- <-;discriminate A].
rewrite G;destruct(negb(bool_decide(w=n2w 0)))in E|-*.
- rewrite(back_offset x i 8 16 eq_refl);exact(loaded u t r _ _(YBj u _ x i(n2w 8)Xu Iu)E A).
- rewrite(back_offset x i 16 8 eq_refl);exact(loaded u t r _ _(YBj u _ x i(n2w 16)Xu Iu)E A).
Qed.
Definition YeGn {F} key(s:state 64 F)r t:=clock t=clock s /\
 (YmW r=true ->exists a,memaddrs s a /\slot s a /\
 t=set_var key(panSem.Val(memory s(picked s a)))s).
Lemma Yghj {F} (s : state 64 F)r t : evaluate(leaf_body,s)=(r,t) ->
YeGn(strlit "n")s r t.
Proof.
unfold leaf_body,Yh,guestFn_htab_find_leaf;cbn[panLang.body].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with |- context[match eval s ?e with _ => _ end] => destruct(eval s e)as[v|]eqn:Read end;
[|intros E;injection E as <- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as <- <-;split; [reflexivity|discriminate]].
match goal with |- context[evaluate(Seq ?first ?second,?st)] =>
set(inner := st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as <- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>
rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;
destruct(eval inner g)as[[[w]|xs|nm xs]|]end;
try solve[injection S as <- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
pose proof(proj1(QFl.Ygki _ _ _ _ _ _ _ S))as C.
split;[exact C|].
intro A.
destruct(fork_value s v _ _ Read S A)as(a & D & Sl & ->).
exists a;split;[exact D|split;[exact Sl|apply YbOn;discriminate]].
Qed.

Lemma Yjv4 {F} (s:state 64 F)r t : evaluate(Yzz,s)=(r,t) ->
clock s<=1+clock t \/ exists addr,memaddrs s addr /\ slot s addr /\ 0<clock s /\
evaluate(Yzz,set_var(strlit "n") (panSem.Val(memory s(picked s addr))) (dec_clock s))=(r,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yzz evaluate_body]in E.
destruct(eval s(YAG(strlit "n")))as[[[w]|fs|nm fs]|]eqn:G;try(injection E as <- <-;left;lia).
destruct(negb _)in E;[|injection E as <- <-;left;lia].
destruct(clock s=?0)eqn:C in E;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:B in E.
destruct(Yghj _ _ _ B)as(Cl & Next);cbn[clock dec_clock set_clock]in Cl.
destruct(YmW res)eqn:Again.
- destruct(Next eq_refl)as(addr & Dom & Sl & ->);right;exists addr;split;[exact Dom|split;[exact Sl|split;[lia|]]].
destruct res as[res|];[destruct res|];try discriminate Again;unfold dec_clock in E;rewrite pick_clock in E;exact E.
- destruct res as[res|];[destruct res|];try discriminate Again;injection E as <- <-;left;lia.
Qed.

Definition YAg:N:=972029936.
Definition pos_at {F}(s:state 64 F)j:word 64:=
 n2w((84410368+j)*32+((base_of s+24)mod 32)).
Lemma Ycsd {F}(s:state 64 F)addr:ordinaryDomain addr ->slot s addr ->
 exists j,j<YAg /\addr=pos_at s j.
Proof.
intros Dom Rem;unfold slot in Rem;pose proof(Qyy.Ya2V _ Dom)as[Lo Hi].
unfold Qyy.YRR in Lo;unfold Qyy.YcQ in Hi.
pose proof(N.div_mod(w2n addr)32 ltac:(discriminate))as Div.
pose proof(N.mod_lt(w2n addr)32 ltac:(discriminate))as Md.
exists(w2n addr/32-84410368);split;[unfold YAg;lia|].
unfold pos_at;rewrite <-Rem.
replace((84410368+(w2n addr/32-84410368))*32+w2n addr mod 32)with(w2n addr)by lia.
rewrite n2w_w2n;reflexivity.
Qed.
Definition Ycq0 {F} (s:state 64 F)i:=if i=?0 then s else
set_var(strlit "n") (panSem.Val(memory s(picked s(pos_at s(i-1)))))s.
Theorem YjBS {F}:@Ysi F Yzz(2+YAg).
Proof.
intros s r t M Run Good.
assert(Advance:forall i k o u,i<1+YAg -> evaluate(Yzz,set_clock k(Ycq0 s i))=(o,u) ->
o<>Some TimeOut -> k<=1+clock u \/ exists j,j<1+YAg /\ 0<k /\ evaluate(Yzz,set_clock(k-1) (Ycq0 s j))=(o,u)).
{ intros i k o u _ E _;destruct(Yjv4 _ _ _ E)as[Stop|(addr & In & Sl & Pos & Next)];[left;exact Stop|].
assert(D:ordinaryDomain addr).
{ change(memaddrs(Ycq0 s i)addr)in In;unfold Ycq0 in In;destruct(i=?0);change(memaddrs s addr)in In;rewrite(proj2 M)in In;exact In. }
assert(Sl0:slot s addr).
{ unfold slot,base_of in Sl|-*;unfold Ycq0 in Sl;destruct(i=?0);[exact Sl|].
unfold set_var in Sl;cbn[set_clock set_locals locals]in Sl;rewrite FLOOKUP_UPDATE in Sl;destruct(decide _)in Sl;[discriminate|exact Sl]. }
destruct(Ycsd s _ D Sl0)as(j & Small & ->);right;exists(1+j);split;[lia|split;[exact Pos|]].
unfold Ycq0 in *;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;rewrite pick_clock in Next;destruct(i=?0);[exact Next|].
rewrite pick_n in Next;unfold set_var in Next;cbn[dec_clock set_clock clock set_locals locals memory]in Next;rewrite FUPDATE_EQ in Next;exact Next. }
eapply(Yb07 Yzz(Ycq0 s) (1+YAg)Advance(clock s)0);[unfold YAg;lia| |exact Good].
change(evaluate(Yzz,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.
Theorem YcXt {F}:@Ysi F(Yh guestFn_htab_find_leaf) (2+YAg).
Proof.
apply Yapv,Yapv,Yapv;replace(2+YAg)with((2+YAg)+0)by lia.
apply YayZ;[apply YjBS|]. apply Y9q,Ycsc,Ybe4;reflexivity.
Qed.
Lemma tight_leaf {F}:@Ycm F YI(Yh guestFn_htab_find_leaf)41797287358.
Proof.
apply(@Ya4y F _(2+YAg));[vm_cast_no_check(eq_refl(Some 41797287358))|exact YcXt].
Qed.

End LeafFix.

Module TableFix.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH.
Import QN Qb6 Qdn.
Import QJ.
Import Qnj Qqg QCU.

Open Scope N_scope.
Import ListNotations QqD Qyy Qaq2 Qade QuR.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YbM6 YaZ YvG fixed_rows.
Definition seed:=Qb7o.economical |+ (strlit "sk_make",1700) |+ (strlit "memeq",CompareFix.fast_Ya6i) |+ (strlit "htab_find_leaf",41797287358).
Lemma seed_ok {F}:@Ydk F(YaZ seed).
Proof.
unfold seed;refine(YmI _ _ _ _ _ _ _ Qaq2.leaf_lookup LeafFix.tight_leaf).
refine(YmI _ _ _ _ _ _ _ Qyy.YaCr CompareFix.fast_YbJ6).
refine(YmI _ _[(strlit "addr",One);(strlit "key",One)]_ One _ Qb7o.economical_ok _(QcQb.key_budget F)).
match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end.
Qed.
(* The code hash and empty trie comparisons have a literal length. *)
Definition hash_cmp:Qnj.row:=(strlit "memeq",([Qnj.top;Qnj.top;(32,32)],(819,Qnj.top))).
Lemma hash_fine F:Qnj.row_fine F hash_cmp.
Proof.
intros ps b sh D s vs M Loc Sh Rg;cbn[fst snd hash_cmp]in D,Rg|-*.
rewrite Qyy.YaCr in D;injection D as <- <- <-.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|u[|v[|z[|w vs]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R];inversion_clear R as[|? ? ? ? _ R1].
inversion_clear R1 as[|? ? ? ? V _].
assert(W:exists x,z=ValWord x).
{ pose proof(f_equal(fun l=>List.nth 2 l panLang.One)Sh)as Q;cbn in Q;destruct z as[[x]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(x & ->);change(32<=w2n x /\ w2n x<=32)in V.
assert(E:w2n x=32)by lia.
assert(x=n2w 32)as ->by(rewrite <-E,n2w_w2n;reflexivity).
intros r t k _ _ Work;split;[|intros;apply Qnj.top_all].
refine(QaWz.Yci4 s 32 819 k _ _ _ Work).
- vm_cast_no_check(eq_refl(Some 819)).
- unfold QU.Ya,QbBW.cn;rewrite Loc;cbn[List.map list.MAP ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;cbn;repeat (destruct(decide _);try congruence);reflexivity.
- apply N.ltb_lt;vm_cast_no_check(eq_refl true).
Qed.
Definition literal:=Qnj.known seed[hash_cmp].
Lemma literal_ok {F} root(start:state 64 F):Q6A.holds root start literal.
Proof. exact(Q6A.fine_rows root start _ (Qnj.known_ok F seed _ seed_ok (List.Forall_cons _ (hash_fine F) (List.Forall_nil _)))). Qed.
Definition names:=List.map strlit["acct_is_empty";"htab_get";"htab_has";"htab_del";"nodedb_lookup";"ws_get_code";"is_warm_address";"access_gas_cost";"get_transient_storage"].
Definition quoted:=List.fold_left(YbM6 Yii (hash_cmp::fixed_rows) 200)names seed.
Definition extra_rows:list(mlstring*N):=Eval vm_compute in
 List.map(fun f=>(f,match YaZ quoted f with Some k=>k|None=>0 end))(strlit "memeq"::strlit "htab_find_leaf"::strlit "sk_make"::names).
Local Opaque seed.
Lemma quoted_ok {F} root(start:state 64 F):Ykr root start(YaZ quoted).
Proof.
refine(Ycxs root start YvG Yii YQH YaKW (hash_cmp::fixed_rows) 200 names seed(List.Forall_cons _ (hash_fine F)(fixed_rows_ok F))_).
intros f ps p sh n D Q;apply Yfu;exact(seed_ok _ _ _ _ _ D Q).
Qed.
Local Opaque quoted.
Lemma extra_ok {F} root(start:state 64 F):List.Forall(Ycg root start)extra_rows.
Proof.
assert(G:forall a,YaZ quoted(fst a)=Some(snd a) ->Ycg root start a).
{ intros a A ps p sh Decl;exact(quoted_ok root start _ _ _ _ _ Decl A). }
repeat (apply List.Forall_cons;[apply G;match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|]);apply List.Forall_nil.
Qed.

End TableFix.

Module LiveTable.
Import string mlstring panLang ffi Submission QJ9 QOT.
Import QSz QQJ QTl lemmas asm Q9J.
Import QWR Q4e Q6A Q0Z panSem panProps extra.
Import Classical.
Import words.
Import Qts QIB.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import QaH QJ Qa1.
Import QuR Qt9 Qh4 Qyk.
Import Qws QKE Q0K QnC QaaI Q5l QauQ Base QN.
Import QT Qnj QwZ Lia List.
Import Qyy QUx Qauz.
Import Qade QDW Q1e Q74 QNZ QaHd QaEP.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Definition lean_rate:=ScanFix.lean_builder_rate.
Definition witness_rate:=Qco2.witness_rate.
Definition few_pre:=PreFix.few_pre.
Definition Yh9:=HeapWS.ws_layers.
Definition YJe:=HeapWS.ws_environment.
Definition more_extras:=List.app QaEP.more_extras ((strlit "decode_account_from_leaf",QcoK.leaf_cost)::TableFix.extra_rows).
Lemma more_from {F} (s:state 64 F):List.Forall(Ycg YU s)Yi8 ->
Ycj YU s(Yh guestFn_destroy_storage)Yqd ->List.Forall(Ycg YU s)more_extras.
Proof.
intros G Site;unfold more_extras;apply List.Forall_app;split;[exact(Qa2x.more_from s G Site)|].
constructor;[exact(List.Forall_inv(ReadFix.seed_ok YU s))|apply TableFix.extra_ok].
Qed.
Lemma body_decl f (b:prog 64):option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some b ->
 exists ps sh,FLOOKUP Yi f=Some(ps,(b,sh)).
Proof. destruct(FLOOKUP Yi f)as[[ps[p sh]]|];[intro H;injection H as ->;exists ps,sh;reflexivity|discriminate]. Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YU s ->Yfq witness_rate root start(QnC.Ydb Yh9) ->
Yfq witness_rate YU s(QnC.Ydb Yh9).
Proof. intros At E f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Local Abbreviation ws_quote:=(grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)).
Definition fast_fee:=Eval vm_compute in HeapPairing.value ws_quote.
Lemma fast_fee_ok:Yg1 ws_quote fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YeT:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_fee:=Eval vm_compute in HeapPairing.value(QnC.Ydb Yh9(strlit "_decode_witness_node")).
Definition decode_row:YeT:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Lemma ws_holds:Yfc lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start)100%nat _[]_ s(YhP _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma decode_holds:Yfc lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QnC.Ydb Yh9(strlit "_decode_witness_node")=Some decode_fee)by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:Qh4.floor_ok body=true).
{ assert(J:option_map(fun d=>Qh4.floor_ok(fst(snd d)))(FLOOKUP Yi(strlit "_decode_witness_node"))=Some true)
 by(vm_cast_no_check(eq_refl(Some true))).
 rewrite D in J;exact(f_equal (fun o=>match o with Some b=>b|None=>false end) J). }
refine(Q5l.YPG witness_rate lean_rate s body _ _ B M H(P s Site M H));apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
End Rows.
Definition few_paid T X:=YkZ lean_rate T X 200 late_names(ws_row::YkZ lean_rate T X 200 tab_names[Ykb few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Lemma few_paid_hold:List.Forall(Yfc lean_rate root start) (few_paid(op_rows more_extras)op_loops).
Proof.
unfold few_paid;apply Yup;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply Yup;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=Yko lean_rate T X P 200 late_names(ws_row::Ypt lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=Yko lean_rate T X P 200 YasK(low_base T X P).
Definition low_high T X P:=Yko lean_rate T X P 200 Y5b(low_mid T X P).
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg Qts.walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Lemma low_base_hold P:List.Forall(Ycg root start)P ->List.Forall(Yfp lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply YCb;[exact T|apply op_loops_hold|exact Q|constructor;[exact(Yag9 _ _ _ _(ws_holds root start Given))|]].
apply YavK;[exact T|apply op_loops_hold|exact Q|constructor;[exact(GrowFix.grow_alive root start)|]].
exact(List.Forall_impl _(Yag9 _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Yfp lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Yfp lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End LiveTable.

Module SetFix.
Import string mlstring panLang ffi Submission lemmas.
Import asm panSem panProps extra.
Import Classical.
Import words.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import QJ.
Import QaaI Base QN.
Import QT Qnj Lia List.
Import QDW.
Import Q1e QNZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations Qaln QaRy LiveTable.
Local Abbreviation setb:=(Yh guestFn_htab_set).
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma set_row_holds:(forall u,reached root start setb u ->Qao5.set_ok u) ->Yfp lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in *.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Ds in D;injection D as <- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp & r & Rd).
refine(YcxU lean_rate s hp r _ ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))Rd H _).
rewrite Lo;reflexivity.
Qed.
End Under.
End SetFix.

Module ReadRowsFix.
Import string mlstring panLang ffi Submission QOT QTl lemmas.
Import asm Q9J Q4e panSem panProps.
Import extra Classical.
Import words Qts.
Import Basic finite_map.
Import alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge.
Import NatE Observations SourceSemantics SubmissionModel.
Import QuR Qt9 QKE.
Import QnC QaaI Base Qnj.
Import Lia List QUx.
Import Qade QDW Q1e QNZ QaHd QaEP.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations Qaxj Qxt QaRy Qazz LiveTable.
Definition read_rows T X P:=Yko lean_rate T X P 200[(strlit "htab_get",[top;top])] (low_high T X P).
Definition or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition read_fees T X P R:=(or_zero(Qts.Ydb R(strlit "htab_get") [top;top]),or_zero(lwalk lean_rate T X P R 200[]YbmX),or_zero(lwalk lean_rate T X P R 200[]YZp),
or_zero(lwalk lean_rate T X P R 200[]Yts),or_zero(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))).
Definition fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in read_fees T X P(read_rows T X P)).
Definition get_fee:=Eval vm_compute in fst(fst(fst(fst fees))).
Definition zero_fee:=Eval vm_compute in snd(fst(fst(fst fees))).
Definition test_fee:=Eval vm_compute in snd(fst(fst fees)).
Definition witness_fee:=Eval vm_compute in snd(fst fees).
Definition back_fee:=Eval vm_compute in snd fees.
Lemma fees_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_rows T X P in
Yg1(Qts.Ydb R(strlit "htab_get") [top;top])get_fee &&(Yg1(lwalk lean_rate T X P R 200[]YbmX)zero_fee &&(Yg1(lwalk lean_rate T X P R 200[]YZp)test_fee &&
(Yg1(lwalk lean_rate T X P R 200[]Yts)witness_fee &&Yg1(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))back_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_rows_hold:List.Forall(Yfp lean_rate root start) (read_rows T op_loops P).
Proof. unfold read_rows;apply YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_high_hold root start Given Pre Hot)]. Qed.
End Under.
End ReadRowsFix.

Module SlabFix.
Import string mlstring panLang ffi Submission QOT.
Import QTl lemmas asm Q9J Q4e panSem.
Import panProps extra.
Import QvI QqG Classical words Q5r.
Import QaS QaO.
Import Basic alignment.
Import option SourceAllocation list rich_list.
Import Qk8 QTe pan_commonProps Ast GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qaa.
Import QaH Q3E.
Import Q3Y QuR Qt9 QV6 Qh4 QIA.
Import QKe QDV Qws QKE QnC QaaI Base Qay.
Import Lia List Qi2 QUx.
Import Qade Qaqe Qath QNZ QaHd QaEP Qaxj QaRy.
Import QFl QwB.
Import alist finite_map Qan Parameters HostMemory.
Import Qcp Qas QT QU QQ Qip QJ QfY Qac QN.
Import QaG QxZ QDW QoG Qad QXp Q1e Qts.
Import Qnj Qam Qs5 Qax Qwy QaA Qaq Qxt.
Import Qazz QaeX QaSd Qvr.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk Yko.
Import QaGo LiveTable ReadRowsFix.
Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition witness_new T X P:=Yko lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] ((leaf_name,([top],leaf_price))::read_rows T X P).
Definition slab_fee:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in or_zero(lwalk lean_rate T X P(witness_new T X P)200[]Yts)).
Lemma slab_fee_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in Yg1(lwalk lean_rate T X P(witness_new T X P)200[]Yts)slab_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Read.
Context {F:Type}.
Local Abbreviation C:=lean_rate.
Lemma Rate:12<=C.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first key:word 64.
Local Abbreviation marks:=(@Qxt.marks F bs pl rows n bo arr tx log builder msg fence first key).
Local Abbreviation get_fee:=Qa1x.get_60.
Variables ws child nib:word 64.
Variable kinds:word 64 ->trie_block_kind.
Variable live:word 64 ->Prop.
Local Abbreviation slab:=(fun x:state 64 F=>Y0o x ws bs child nib kinds live).
Variables(root:prog 64)(start:state 64 F).
Lemma get_frame_passes i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(YMh d)q)s ->mapped s ->has_heap s ->
(forall en,marks i en ->Yl en=Yl s ->reached root start q en ->mapped en ->has_heap en ->YhV C en q b) ->
YhV C s(DecCall(strlit "w")sh(strlit "htab_get")(YMh d)q)(YI(DecCall(strlit "w")sh(strlit "htab_get")(YMh d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply Y7f;[exact M| |].
- intros body ls rt(vs & Args & L & _).
destruct(YcTW bs pl rows n bo arr tx log builder msg fence first d s(proj1 K))as(hp & row & Ptr & Lim & Slot & Ready).
assert(G:FLOOKUP(globals s)(strlit(Ya9C d))=Some(ValWord(Ya0b bs tx d)))by(destruct(Ya4E bs pl rows n bo arr tx log builder msg fence first key i s K);destruct d;assumption).
pose proof(YaJT s(strlit(Ya9C d)) (Ya0b bs tx d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold YMh in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as <- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(Qa1x.Ybw9 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(YGK s en hp row E Ready).
- intros en Cr Me He Keep;assert(Fr:Yl en=Yl s).
2:{ refine(Q en(marks_frame bs pl rows n bo arr tx log builder msg fence first key i s en K Fr _)Fr(reached_child _ _ _ _ _ _ At Cr)Me He).
unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K)). }
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _ |-_=>destruct H as(vs & Args & L & _)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(YAJ st u v(proj1 M)E)end.
Qed.
Lemma region_low(x:state 64 F)a:Yak x bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n ws ->
w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->
YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88) /\YA(n2w 88)(w2n bs+80-88)a.
Proof.
intros _ Low L U;split;[left;left;right;right;right;right;right;split;reflexivity|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YF)with 2701132496 in Low;lia.
Qed.
Lemma slab_frame(x y:state 64 F):slab x ->Yl y=Yl x ->slab y.
Proof.
intros S E;refine(YayB x y _ _ _ _ _ _ S(fun k _=>f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E)(fun a _ _=>f_equal(fun st:state 64 F=>memory st a)E)).
Qed.
Lemma kept_slab(x y:state 64 F):globals y=globals x \/(forall k,List.In k YDC ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory y a=memory x a) ->slab x ->slab y.
Proof.
intros G Tb Keep Sl;pose proof Sl as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
refine(YayB x y _ _ _ _ _ _ Sl _ _).
- destruct G as[G|G];[intros k _;now rewrite G|exact G].
- intros a L U;destruct(region_low x a Tb Fr L U)as(R & Cell);exact(Keep _ _ a R Cell).
Qed.
Lemma transaction_slab(x y:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->
Ya x(strlit "addr")key ->evaluate(mark_at "ts" 8,x)=(None,y) ->slab x ->slab y.
Proof.
intros Tb M A E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj1 marks_keep)E))Tb _ Sl).
exact(YaCP x y bs tx msg fence first _(Build_record_table 8 20 24 32)"addr" key Tb(or_introl eq_refl)M A E).
Qed.
Lemma block_slab(x y:state 64 F)rv:Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return rv),y) ->slab x ->slab y.
Proof.
intros Tb M E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj2 marks_keep)E))Tb _ Sl).
exact(YbhX x y bs tx msg fence first _ rv Tb M E).
Qed.
Local Abbreviation deep:=(fun x:state 64 F=>YaG(w2n bs)(globals x)).
Lemma one_shot f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->
QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0 /\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof. exact(one_argument key f body0 s body ls rt). Qed.
Lemma leaf_entry(u s:state 64 F):mapped u ->Ya u(strlit "addr")key ->reached Yts u leafb s ->Yl s=Yl u /\Ya s(strlit "addr")key.
Proof.
intros M A At;destruct ask_shape as(Sh & Ex1 & N1 & N2 & Ex2);destruct leaf_root as(L1 & L2 & L3 & L4).
destruct(QnK.step_call _ _ _ _ _ _ leaf_mark leafb s N2 L4 At)as[(b & ls & rt & En & In)|(b & ls & rt & val & m & En & Run & _ & _ & In)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Cm.
pose proof(Qax.YaT _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals u)m))=Yi)Ex2 In)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot(strlit "ws_get_account_optional") (ask_body,One)u b ls rt ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)M A En)as(-> & Ax);cbn[fst]in In.
set(x:=set_locals ls(dec_clock u))in *.
assert(Mx:mapped x)by exact M.
rewrite Sh in In,N1.
destruct(QnK.step_call _ _ _ _ _ _ leaf_mark leafb s N1 L4 In)as[(b & l1 & r1 & En1 & In1)|(b & l1 & r1 & val & m & En1 & Run & _ & _ & In1)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mx))as Cm.
pose proof(Qax.YaT _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals x)m))=Yi)Ex1 In1)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot leaf_name(leafb,Comb[One;One;One])x b l1 r1 ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)Mx Ax En1)as(-> & Ay);cbn[fst]in In1.
destruct(YCl(Yxn leafb)leafb _ leafb s L1 L2 L3(proj1 Mx:code(set_locals l1(dec_clock x))=Yi)In1 L4)as(_ & ->).
split;[reflexivity|exact Ay].
Qed.
Lemma leaf_row(u:state 64 F):mapped u ->Ya u(strlit "addr")key ->slab u ->deep u ->Yfp C Yts u(leaf_name,([top],leaf_price)).
Proof.
intros M A Sl(hp & Hp & Lo & Hi)ps body sh D s vs At Ms Hs _ _ _;cbn[fst snd]in *.
assert(Dg:FLOOKUP Yi leaf_name=Some([(strlit "addr",One)],(leafb,Comb[One;One;One])))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Dg in D;injection D as _ <- _.
destruct(leaf_entry u s M A At)as(Fr & As).
refine(YW6 C s leafb leaf_price ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)Ms Hs _).
refine(YcVZ s ws bs child nib kinds live hp key Ms(slab_frame u s Sl Fr)As _ Lo Hi).
unfold Yo;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))Fr:FLOOKUP(globals s)(strlit "heap_ptr")=_);exact Hp.
Qed.
Lemma record_step(en u:state 64 F)i:marks i en ->mapped en ->slab en ->evaluate(record_call,en)=(None,u) ->slab u /\deep u /\Ya u(strlit "addr")key.
Proof.
intros(Tb & Ph & A)M Sl E.
pose proof Tb as(hp & _ & _ & _ & H & _ & Lim & B1 & B2 & B3 & B4 & B5 & _).
destruct(QgM.call_none _ _ _ _ E)as(b & ls & rt & v & z & En & Run & ->).
destruct(one_shot(strlit "record_pre_state_read") (record_body,One)en b ls rt ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)M A En)as(Eb & _);cbn[fst]in Eb;subst b.
split;[|split;[|exact A]].
- refine(slab_frame z(set_locals(locals en)z)_ eq_refl).
refine(block_slab(set_locals ls(dec_clock en))z v _ M Run(slab_frame en _ Sl eq_refl)).
exact(Ycd en(set_locals ls(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tb).
- refine(YWE record_call en _(w2n bs)None(proj1 M)ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)_ E I).
exists hp;split;[exact H|lia].
Qed.
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start Yts u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->YhV C u Yts slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(Ycg Yts u)more_extras)
by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(Yn _ _ _ _ _ _ At Ax))).
assert(P2:Yfc lean_rate Yts u(Ykb few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
assert(H2:Yfq witness_rate Yts u(QnC.Ydb Yh9))
by(intros f0 ps' b rt n0 D' Q;exact(YoE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold Yts u more_extras G2)as Ts.
pose proof(few_paid_hold Yts u G2 P2 H2)as Ps.
refine(Yazj C Yts u T X P(witness_new T X P)Ts(op_loops_hold Yts u)Ps _ Yts slab_fee u(YhP _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply YCb;[exact Ts|apply op_loops_hold|exact Ps|constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold Yts u G2 P2 H2)]].
Qed.
Lemma slab_lookup i d q b(s:state 64 F):marks(Some i)s ->slab s ->
reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YMh d) (Seq YZp q)))s ->mapped s ->has_heap s ->
(forall en,marks(after i)en ->slab en ->reached root start q en ->mapped en ->has_heap en ->YhV C en q b) ->
YhV C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YMh d) (Seq YZp q)))
(1+(mark_fee+(YI(DecCall(strlit "w")pair_shape(strlit "htab_get")(YMh d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K Sl At M H Q;destruct(five _ _ _ _ _ fees_checked)as(_ & _ & Q3 & _ & _).
apply YAA;[exact(YcGx C Rate bs pl rows n bo arr tx log builder msg fence first key _ s K M H)|].
intros u E Hu;pose proof(YcXz C Rate bs pl rows n bo arr tx log builder msg fence first key i s u K M E)as Ku;pose proof(YP _ _ _ _ E M)as Mu.
pose proof(transaction_slab s u(proj1 K)M(proj2(proj2 K))E Sl)as Su.
refine(get_frame_passes(after i)pair_shape d(Seq YZp q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Fr Ae Me He;apply YAA.
{ exact(Yazj C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ en(YhP _ _ Q3) (reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros v Ev Hv;destruct read_shapes as(_ & _ & _ & _ & e & r & Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite <-Sh in Ev;exact(Q en Ke(slab_frame u en Su Fr) (reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Lemma pre_state_slab(s:state 64 F):marks(Some false)s ->slab s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->
YhV C s(Yh guestFn_get_pre_state_account_optional)(Ybit zero_fee test_fee slab_fee).
Proof.
destruct read_shapes as(<- & _ & Rg & _);intros K Sl At M H;unfold Ycv7,Ybit in *;rewrite Rg in *.
refine(slab_lookup false false(Seq record_call Yts)_ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_ & Q2 & _ & _ & _);apply YAA.
{ exact(Yc4D C Rate root start bs pl rows n bo arr tx log builder msg fence first key T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_(YhP _ _ Q2)None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros u E Hu;destruct(record_step en u None Ke Me Se E)as(Su & Du & Au).
exact(witness_alive u(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YP _ _ _ _ E Me)Hu Su Du Au).
Qed.
Theorem account_slab(s:state 64 F):marks(Some true)s ->slab s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->
YhV C s(Yh guestFn_get_account_optional)(YHt zero_fee test_fee slab_fee back_fee).
Proof.
destruct read_shapes as(_ & <- & _ & Rg & _);intros K Sl At M H;unfold YceE,YHt in *;rewrite Rg in *.
refine(slab_lookup true true Yb6I _ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_ & _ & _ & _ & Q5);apply Y7f;[exact Me| |].
- intros body ls rt Enter.
destruct(one_shot(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)Me(proj2(proj2 Ke))Enter)as(Eb & A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(pre_state_slab _(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A) (slab_frame en _ Se eq_refl)Rb Me He).
- intros z Cr Mz Hz _;exact(Yazj C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ z(YhP _ _ Q5) (reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
Definition slab_account_fee:N:=Eval vm_compute in YHt zero_fee test_fee slab_fee back_fee.
Lemma slab_account_fee_is:YHt zero_fee test_fee slab_fee back_fee=slab_account_fee.
Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->slab_reads root start ->Yfp lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in *.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Dg in D;injection D as _ <- _.
destruct(Rd s At)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & ws & child & nib & kinds & live & K & Sl).
rewrite <-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End SlabFix.

Module SubFix.
Import string mlstring panLang ffi Submission QJ9 QOT.
Import QTl lemmas asm Q9J Q4e.
Import panSem panProps extra.
Import Classical words.
Import QIB.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics.
Import SubmissionModel.
Import Qws QKE QnC QaaI Base.
Import Lia List Qyy QUx.
Import Qade QNZ QaHd QaEP Qaln Qaa QaH.
Import QN QJ.
Import QwZ QuR Qts Qnj.
Import Qyk Q1e Qaxj QDW Qazz QaRy.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations LiveTable.
Definition sub_table(f:funname) (l:list rng) (R0:list YeT->list YeT)T X P:=CopyLive.Yko lean_rate T X P 200[(f,l)] (R0(low_high T X P)).
Definition sub_fee f l R0:N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in fee_or_zero(Qts.Ydb(sub_table f l R0 T X P)f l).
Definition sub_ok(r:YeT)R0:bool:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in row_in(sub_table(fst r) (fst(snd r))R0 T X P)r.
Definition with_rows(A:list YeT) (R:list YeT):=(A++R)%list.
Definition key_row:YeT:=Eval vm_compute in(strlit "warm_storage_key",([top;top],sub_fee(strlit "warm_storage_key") [top;top] (with_rows[set_only_row]))).
Definition rec_row:YeT:=Eval vm_compute in(strlit "record_pre_state_read",([top],sub_fee(strlit "record_pre_state_read") [top] (with_rows[set_only_row]))).
Lemma key_checked:sub_ok key_row(with_rows[set_only_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma rec_checked:sub_ok rec_row(with_rows[set_only_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg Qts.walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid YIQ.
Definition walk_facts {F} (root:prog 64) (start:state 64 F):Prop:=
List.Forall(Ycg root start)more_extras /\Yfc lean_rate root start(Ykb few_pre) /\
Yfq witness_rate root start(QnC.Ydb Yh9).
Lemma walk_facts_at {F} root(start:state 64 F)body s:walk_facts root start ->reached root start body s ->walk_facts body s.
Proof.
intros(Given & Pre & Hot)At;split;[|split].
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(Yn _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YoE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
Lemma sub_row {F} (root:prog 64) (start:state 64 F) (r:YeT)A ps0 body0 sh0:walk_facts root start ->
FLOOKUP Yi(fst r)=Some(ps0,(body0,sh0)) ->sub_ok r(with_rows A)=true ->
(forall s,reached root start body0 s ->List.Forall(Yfp lean_rate body0 s)A) ->Yfp lean_rate root start r.
Proof.
intros W D0 Ok Rows ps body sh D s vs At M H Lo Sh Rg.
rewrite D0 in D;injection D as <- <- <-.
pose proof(walk_facts_at root start body0 s W At)as(Given & Pre & Hot).
pose proof(row_in_in _ _ Ok)as Ra.
assert(Hold:List.Forall(Yfp lean_rate body0 s) (sub_table(fst r) (fst(snd r)) (with_rows A) (op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops))).
{ unfold sub_table;apply CopyLive.YCb;[exact(op_rows_hold body0 s more_extras Given)|apply op_loops_hold|exact(few_paid_hold body0 s Given Pre Hot)|].
unfold with_rows;apply List.Forall_app;split;[exact(Rows s At)|exact(low_high_hold body0 s Given Pre Hot)]. }
exact(proj1(List.Forall_forall _ _)Hold r Ra ps0 body0 sh0 D0 s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
End SubFix.

Module MarkFix.
Import string mlstring panLang ffi Submission lemmas.
Import asm panSem panProps extra.
Import Classical.
Import words.
Import Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import QaaI.
Import Base Lia List.
Import Qade Qaqe QxZ QNZ QaEP Qxt.
Import Qaln Qay QN QT QJ.
Import QQ Qh4.
Import Qnj QDW QaBt QaRy Qa3H QauA.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QaHe QxZ QDW QdV QJ Qao5 Qnj Qbqt LiveTable SetFix.
Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition key_walk:option N:=option_map fst(op_rows more_extras(strlit "sk_make") [top;top]).
Definition key_fee:N:=Eval vm_compute in fee_or_zero key_walk.
Lemma key_fee_ok:opt_is key_walk key_fee=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma mark_alive {F} (x:state 64 F):mapped x ->has_heap x ->
(forall b ls rt,QJ.entry_call x(strlit "htab_set")mark_args b ls rt ->set_ok(set_locals ls(dec_clock x))) ->
YhV lean_rate x(YdR 24 "k")mark_fee.
Proof.
intros M H Ok;pose proof(proj1 M)as C.
change mark_fee with(YI(YdR 24 "k")+(YIQ+0)).
apply alive_call;[exact M| |exact mark_pure| |].
- intros body ls rt En;pose proof(Ok body ls rt En)as R.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
pose proof(Qij.lookup_body x _ _ _ _ _ _ _ _ C En Ds)as ->.
pose proof En as(vs & V & L & _);rewrite C in L.
refine(YczV lean_rate[set_only_row]setb(set_locals ls(dec_clock x))_(strlit "htab_set")mark_args YIQ vs setb ls rt x[]mark_rate(reached_root _ _)M H(knows_none _ x)V L).
constructor;[|constructor];apply set_row_holds;intros u Au.
rewrite(YJl setb(set_locals ls(dec_clock x))u ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)C Au);exact R.
- intros dst tag key h Q;discriminate Q.
- intros dst tag key h en Q;discriminate Q.
Qed.
End MarkFix.

Module PaysFix.
Import lemmas extra string mlstring asm panLang Q7O ffi Submission.
Import words.
Import Q9J.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import Qex.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE.
Import Observations SourceSemantics SubmissionModel QG.
Import QKE QaaI QNZ Base Qnj Qtx Lia List.
Import Qi2 QAL Qaqe.
Import panSem panProps QU QQ QN.
Import QdG QaH.
Import QJ Qay.
Import QiJ Classical Qh4 QxZ Qauz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations Qbhm QAL QaeX QaSd QxZ Qbx8.
Local Opaque evaluate Yi guestAst source_work.
Import LiveTable.
Section Pays.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Local Abbreviation C:=lean_rate.
Implicit Types W:panSem.v 64 ->fmap varname(panSem.v 64) ->Prop.
Definition pays W s p b g:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->alive r=true ->has_heap t /\
(k+C*room t+g<=b+C*room s \/((forall v,r=Some(panSem.Return v) ->W v(globals t)) /\k+C*room t<=b+C*room s)).
Definition passed(r:option(panSem.result 64)):bool:=match r with Some(panSem.Return _)|Some(panSem.Exception _ _)|Some(panSem.FinalFFI _)=>true|_=>false end.
Definition called W s p b g:=forall r t k,passed r=true ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->alive r=true ->has_heap t /\
(k+C*room t+g<=b+C*room s \/((forall v,r=Some(panSem.Return v) ->W v(globals t)) /\k+C*room t<=b+C*room s)).
Lemma pays_called W s p b g:pays W s p b g ->called W s p b g.
Proof. intros P r t k _;exact(P r t k). Qed.
Lemma pays_more W s p b g b' g':pays W s p b g ->b<=b' ->g'<=g ->pays W s p b' g'.
Proof. intros P A B r t k E Nt K Al;destruct(P r t k E Nt K Al)as(H & [X|(V & X)]);(split;[exact H|]);[left;lia|right;split;[exact V|lia]]. Qed.
Lemma pays_alive W s p b g:YhV C s p b ->(forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->W v(globals t)) ->pays W s p b g.
Proof. intros P V r t k E Nt K Al;destruct(P r t k E Nt K Al)as(X & Y);split;[exact Y|right;split;[intros v ->;exact(V v t E)|exact X]]. Qed.
Lemma pays_done W s p b g:pays W s p b g ->YhV C s p b.
Proof. intros P r t k E Nt K Al;destruct(P r t k E Nt K Al)as(Y & [X|(_ & X)]);split;[lia|exact Y|exact X|exact Y]. Qed.
Lemma pays_seq W s p q a b g:YhV C s p a ->(forall v t,evaluate(p,s)=(Some(panSem.Return v),t) ->W v(globals t)) ->
(forall u,evaluate(p,s)=(None,u) ->has_heap u ->pays W u q b g) ->pays W s(Seq p q) (1+(a+b))g.
Proof.
intros P V Q r t k E Nt K A;destruct(seq_split s p q r t k E Nt K)as(o & u & j & Ei & Jq & [((o1 & ->) & -> & -> & ->)|(-> & i & Eq & Iw & ->)]).
- destruct(P _ _ _ Ei Nt Jq A)as(X & Y);split;[exact Y|right;split;[intros v Er;injection Er as ->;exact(V v u Ei)|lia]].
- destruct(P _ _ _ Ei ltac:(discriminate)Jq eq_refl)as(X & Y);destruct(Q u Ei Y r t i Eq Nt Iw A)as(H & X2);split;[exact H|].
destruct X2 as[X2|(V0 & X2)];[left;lia|right;split;[exact V0|lia]].
Qed.
Lemma pays_call W' W s key sh f args q h g T T0 g':mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->called W' (set_locals ls(dec_clock s))body h g) ->
(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->YhV C en q T) ->
(forall en v,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->FLOOKUP(locals en)key=Some v ->W' v(globals en) ->pays W en q T0 g') ->
T+g'<=T0+g ->g'<=g+T0 ->pays W s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(h+T0))g'.
Proof.
intros M P Q Q0 N1 N2 r t k E good K A.
rewrite Ybn in K;cbn[work_layer]in K;unfold Yi4 in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as <- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o y0]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in K.
assert(Mz:mapped y0)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in K;
try solve[injection E as <- <-;first[discriminate A|
match type of B with _=(?o0,_)=>destruct(Bd o0 _ _(eq_refl:passed o0=true)B Good J A)as(Y & X)end;change(room(set_locals ls(dec_clock s)))with(room s)in X;injection K as <-;split;[exact Y|change(room(empty_locals y0))with(room y0);
destruct X as[X|(_ & X)];[left;lia|right;split;[intros v Bad;discriminate Bad|lia]]]]].
destruct(Bd(Some(panSem.Return v))_ _ eq_refl B Good J eq_refl)as(Y & X);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(andb _ _)eqn:Sh;[|injection E as <- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of K with context[source_work _ q ?entry] =>set(en:=entry)in * end.
assert(Cr:child_run(DecCall key sh f args q)s q en)by(eapply continuation_run;eassumption).
destruct(YaQ YI q en)as[i Hw];rewrite Hw in K.
destruct(evaluate(q,en))as[o2 y]eqn:Qe;injection E as <- <-.
injection K as <-.
lazymatch goal with |-_ /\(_+C*room ?w+_<=_ \/_)=>change(room w)with(room y);change(globals w)with(globals y)end.
destruct X as[X|(V0 & X)].
- destruct(Q en Cr Mz Y o2 y i Qe good Hw A)as(X2 & Y2);change(room en)with(room y0)in X2;split;[exact Y2|left;lia].
- assert(Lk:FLOOKUP(locals en)key=Some v)by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(Q0 en v Cr Mz Y Lk(V0 v eq_refl)o2 y i Qe good Hw A)as(Y2 & X2);change(room en)with(room y0)in X2;split;[exact Y2|].
destruct X2 as[X2|(V1 & X2)];[left;lia|right;split;[exact V1|lia]].
Qed.
Lemma sure_call W' s key sh f args q h T0:mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->YhV C(set_locals ls(dec_clock s))body h) ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->W' v(globals z)) ->
(forall en v,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->FLOOKUP(locals en)key=Some v ->W' v(globals en) ->YhV C en q T0) ->
YhV C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(h+T0)).
Proof.
intros M P V0 Q0 r t k E good K A.
rewrite Ybn in K;cbn[work_layer]in K;unfold Yi4 in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as <- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o y0]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in K.
assert(Mz:mapped y0)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in K;
try solve[injection E as <- <-;first[discriminate A|
match type of B with _=(?o0,_)=>destruct(Bd o0 _ _ B Good J A)as(X & Y)end;change(room(set_locals ls(dec_clock s)))with(room s)in X;injection K as <-;split;[change(room(empty_locals y0))with(room y0);lia|exact Y]]].
pose proof(V0 _ _ _ _ _ En B)as Wv;destruct(Bd _ _ _ B Good J eq_refl)as(X & Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(andb _ _)eqn:Sh;[|injection E as <- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of K with context[source_work _ q ?entry] =>set(en:=entry)in * end.
assert(Cr:child_run(DecCall key sh f args q)s q en)by(eapply continuation_run;eassumption).
destruct(YaQ YI q en)as[i Hw];rewrite Hw in K.
destruct(evaluate(q,en))as[o2 y]eqn:Qe;injection E as <- <-.
injection K as <-.
lazymatch goal with |-_+C*room ?w<=_ /\_=>change(room w)with(room y)end.
assert(Lk:FLOOKUP(locals en)key=Some v)by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(Q0 en v Cr Mz Y Lk Wv o2 y i Qe good Hw A)as(X2 & Y2);change(room en)with(room y0)in X2;split;[lia|exact Y2].
Qed.
Lemma pays_bind W s key sh f args q a b g:mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->YhV C(set_locals ls(dec_clock s))body a) ->
(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->pays W en q b g) ->
pays W s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b))g.
Proof.
intros M P Q.
refine(pays_call(fun _ _=>True)W s _ _ _ _ _ a(b+g) (b+0)b g M(fun body ls rt En=>pays_called _ _ _ _ _(pays_alive _ _ _ _ _(P _ _ _ En) (fun _ _ _=>I)))_(fun en _ Cr Me He _ _=>Q en Cr Me He)_ _);[|lia|lia].
intros en Cr Me He;refine(YBy C en _ _ _(pays_done W en q b g(Q en Cr Me He))_);lia.
Qed.
Lemma alloc_pays W s key n q D g:mapped s ->has_heap s ->
(forall en,child_run(DecCall key One(strlit "alloc") [panLang.Const n]q)s q en ->mapped en ->has_heap en ->YhV C en q D) ->
D+g<=C*w2n n ->pays W s(DecCall key One(strlit "alloc") [panLang.Const n]q) (YI(DecCall key One(strlit "alloc") [panLang.Const n]q)+100)g.
Proof.
intros M H Q N1.
refine(pays_more W s _ _ _ _ _(pays_call(fun _ _=>False)W s _ _ _ _ _ 100(C*w2n n)D 0 g M _ Q(fun _ _ _ _ _ _ Bad=>False_ind _ Bad)_ _)_ _);[|lia|lia|lia|lia].
intros body ls rt En.
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)Yd96(eq_refl:extra.OPT_MMAP(eval s) [panLang.Const n]=Some[ValWord n])En)as(-> & ->).
set(e:=set_locals _(dec_clock s)).
assert(Me:mapped e)by exact M;assert(He:has_heap e)by exact H.
assert(Nd:Ya e(strlit "n")n)by reflexivity.
intros r t k Ps E Nt K A;destruct r as[[| | | |v|tg xn|ev]|];try discriminate Ps;try discriminate A.
- pose proof(alloc_takes e t n v Me He Nd E)as(R & Y);split;[exact Y|left].
pose proof(YcMp(strlit "alloc")s _ _ _ rt 100(Y2G F)M En _ _ _ E Nt K)as Kx;change(room e)with(room s)in R|-*;nia.
- exfalso;cbn[alive]in A;destruct(YfA tg evm_tag)as[->|];[|discriminate A].
destruct En as(vs & _ & L & _);rewrite(proj1 M)in L.
exact(Qauz.grow_calls_free(F:=F) (strlit "alloc")vs _ _ _ eq_refl L e t xn(proj1 Me)E).
Qed.
End Pays.
End PaysFix.

Module ReadLiveFix.
Import string mlstring panLang ffi Submission QOT.
Import QTl lemmas asm Q4e panSem panProps.
Import extra.
Import Classical Q65 words.
Import QIB Qa3.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics.
Import SubmissionModel QwD.
Import Qws QnC QaaI Q5l Q6k.
Import Base Lia List.
Import Qyy QUx Qade Qath QxZ QNZ QaEP.
Import QaH QN QT QJ.
Import QuR QQ QiJ Qh4.
Import Qts Qnj Qyk Q1e Qaxj QDW Qa3H.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations string mlstring panLang ffi Submission QOT.
Import QTl lemmas asm Q4e panSem.
Import panProps extra.
Import Classical Q65 words.
Import QIB.
Import Qa3 Basic finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations.
Import SourceSemantics SubmissionModel QwD.
Import Qws QnC QaaI Q5l.
Import Q6k Base Lia List.
Import Qyy QUx Qade Qath QxZ QNZ.
Import QaEP QaH QN QT.
Import QJ QuR QQ QiJ.
Import Qh4 Qts Qnj Qyk Q1e Qaxj QDW Qa3H.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QaGo Qbqt Qbhm Qbvu Qbyi QaSd QbMq panSem QcQ6 LiveTable SubFix PaysFix.
Local Abbreviation C:=lean_rate.
Local Abbreviation acctb:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition self_fee:N:=Eval vm_compute in match QaWz.YXh 32 with Some n=>n|None=>0 end.
Definition Yd58:N:=Eval vm_compute in 800+leaf_price+self_fee.
Definition Yced:YeT:=Eval vm_compute in(strlit "ws_get_storage",([Qnj.top;Qnj.top],Yd58)).
Definition made_fee:=ReadFix.copy_fee.
Definition mid_fee:=ReadFix.tail_fee.
Definition kept_gain:=Eval vm_compute in lean_rate*56-made_fee.
Lemma gain_fits:made_fee+kept_gain<=lean_rate*w2n(n2w 56:word 64) /\101+(mid_fee+200)<=kept_gain.
Proof. split;apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma mid_shape:Qws.Y1R=read_mid.
Proof. vm_cast_no_check(eq_refl read_mid). Qed.
Local Opaque evaluate Yi guestAst source_work fixed got_shape got_args got_test got_rest root_args root_last read_args read_zero read_last walk awalk lwalk op_rows op_loops YkZ Ypt Yko grow low_high few_paid leaf_price.
Section Read.
Context {F:Type}.
Implicit Types e s u:state 64 F.
Lemma small_alive root (start:state 64 F) s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->YhV lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|]eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(Yaak(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []p n s Sq Re M(knows_none F s))as(B & Fl).
exact(YBy lean_rate s p _ _(YW6 lean_rate s p n Fl M H B)Q).
Qed.
Lemma made_pays ab e u:List.Forall(Ycg ab e)more_extras ->Yfc lean_rate ab e(Ykb few_pre) ->Yfq witness_rate ab e(QnC.Ydb Yh9) ->
reached ab e got_made u ->mapped u ->has_heap u ->pays no_account u got_made 120 kept_gain.
Proof.
intros Given Pre Hot Ru Mu Hu;pose proof heads as(_ & P2 & _);pose proof gain_fits as(G1 & _).
unfold got_made in Ru,P2 |-*.
refine(pays_more no_account u _ _ _ _ _(alloc_pays no_account u _ _ _ made_fee kept_gain Mu Hu _ G1)_(N.le_refl _));[|lia].
intros x Stx Mx Hx;pose proof(reached_child _ _ _ _ _ _ Ru Stx)as Rx.
refine(YW6 C x got_rest made_fee ltac:(vm_cast_no_check(eq_refl true)) Mx Hx _).
intros r t k;exact(Q6k.YaJn ab e ReadFix.root_map(ReadFix.map_ok ab e)_ _ ReadFix.copy_ok x r t k Rx Mx).
Qed.
Lemma empty_read rb e s v:reached rb e read_mid s ->mapped s ->has_heap s ->FLOOKUP(locals s)(strlit "root")=Some v ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some v ->
YhV C s read_mid(200+self_fee).
Proof.
intros R0 M H Lr Lg;pose proof heads as(_ & _ & _ & _ & P1);pose proof smalls as(_ & _ & _ & Q1).
assert(Args:extra.OPT_MMAP(eval s)read_same=Some[v;v;ValWord(n2w 32)]).
{ unfold read_same;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Lr,Lg;reflexivity. }
unfold read_mid in *.
refine(YBy C s _ _ _(sure_call says_one s _ _ _ _ _ self_fee(1+(100+0))M _ _ _)_);[| | |lia].
- intros b ls rt En;destruct(entered s _ _ b ls rt _ _ _ _(proj1 M)same_known Args En)as(-> & ->).
refine(YW6 C(set_locals _(dec_clock s))(Yh guestFn_memeq)self_fee same_floor M H _).
intros r t k Run NotTimeout Work.
refine(QaWz.Yci4 _ 32 self_fee k _ _ _ Work).
+ vm_cast_no_check(eq_refl(Some self_fee)).
+ unfold QU.Ya,QbBW.cn;cbn[set_locals locals MAP ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;cbn;repeat (destruct(decide _);try congruence);reflexivity.
+ apply N.ltb_lt;vm_cast_no_check(eq_refl true).
- intros b ls rt w z En Ew;destruct(entered s _ _ b ls rt _ _ _ _(proj1 M)same_known Args En)as(-> & ->).
assert(Vw:exists x,v=ValWord x).
{ destruct En as(vs0 & A0 & L & _);rewrite Args in A0;injection A0 as <-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite same_known in L.
destruct(andb _ _)eqn:Cc in L;[|discriminate L];apply andb_true_iff in Cc as(_ & Shs);apply bool_decide_spec in Shs.
destruct v as[[x]|?|? ?];[exists x;reflexivity| |];exfalso;clear -Shs;inversion Shs;subst;match goal with X:_ |-_=>cbn in X;discriminate X end. }
destruct Vw as(x & ->);refine(Q65.YdF8 _ _ x w _ Ew);split;reflexivity.
- intros en w Step Me He Lk Wv;unfold says_one in Wv;subst w;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
refine(YAA C en _ _ _ _(small_alive rb e en read_none Q1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ en))Me He)_).
intros u Eu _;exfalso;refine(guard_taken en _ _(n2w 1)u _ _ Eu).
+ cbn[eval lookup_kvar];rewrite Lk;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end.
+ intro Bad;apply(f_equal w2n)in Bad;change (1=0) in Bad;discriminate Bad.
Qed.
Lemma acct_pays e:walk_facts acctb e ->mapped e ->has_heap e ->YbgB e ->pays no_account e acctb Yd56 kept_gain.
Proof.
intros Ww M H Lf;pose proof Ww as(Given & Pre & Hot).
pose proof heads as(P1 & _);pose proof smalls as(Q1 & _).
assert(R0:reached acctb e(DecCall(strlit "leaf")got_shape(strlit "ws_account_leaf")got_args(Seq got_none got_made))e)by(rewrite <-acct_shape;apply reached_root).
set(ab:=acctb)in R0,Ww,Given,Pre,Hot;rewrite acct_shape in P1;rewrite acct_shape.
refine(pays_more no_account e _ _ _ _ _(pays_bind no_account e _ _ _ _ _ leaf_price(1+(100+120))kept_gain M _ _)_(N.le_refl _));[| |change Yd56 with(300+leaf_price);lia].
- intros b ls rt En;destruct(YiCo e _ _ _ _ b ls rt(proj1 M)Yjru En)as(-> & w & Wd).
pose proof(YdDm e(set_locals ls(dec_clock e))Lf eq_refl)as(bs & ws & c & nib & ki & li & hp & Fo & Hp & Lo & Hi).
exact(YW6 C(set_locals ls(dec_clock e))leafb leaf_price Yjrq M H(YcVZ(set_locals ls(dec_clock e))ws bs c nib ki li hp w M Fo Wd Hp Lo Hi)).
- intros en Step Me He;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
refine(pays_seq no_account en _ _ _ _ _(small_alive ab e en got_none Q1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ en))Me He)_ _).
+ intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V & _);injection V as <-;reflexivity.
+ intros u Eu Hu;exact(made_pays ab e u Given Pre Hot(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu)) (YP _ _ _ _ Eu Me)Hu).
Qed.
Lemma root_pays e:walk_facts rootb e ->mapped e ->has_heap e ->YbgB e ->pays empty_root e rootb(500+leaf_price) (kept_gain-101).
Proof.
intros Ww M H Lf;pose proof heads as(_ & _ & P1 & _);pose proof smalls as(_ & Q1 & Q2 & _);pose proof gain_fits as(_ & G2).
assert(R0:reached rootb e(DecCall(strlit "a")One(strlit "ws_get_account_optional")root_args(Seq root_none root_last))e)by(rewrite <-root_shape;apply reached_root).
set(rb:=rootb)in R0,Ww;rewrite root_shape in P1;rewrite root_shape.
refine(pays_more empty_root e _ _ _ _ _(pays_call no_account empty_root e _ _ _ _ _ Yd56 kept_gain(1+(100+100)) (1+(100+0)) (kept_gain-101)M _ _ _ _ _)_ _);[| | |lia|lia|change Yd56 with(300+leaf_price);lia|lia].
- intros b ls rt En;pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _(proj1 M)En acct_known)as Eb.
pose proof(walk_facts_at _ _ _ _ Ww(reached_child _ _ _ _ _ _ R0(bound_run _ _ _ _ _ e b ls rt En)))as Wb;subst b.
exact(pays_called _ _ _ _ _(acct_pays _ Wb M H(YdDm e _ Lf eq_refl))).
- intros en Step Me He;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
refine(YAA C en _ _ _ _(small_alive rb e en root_none Q1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ en))Me He)_).
intros u Eu Hu;exact(small_alive rb e u root_last Q2(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu)) (YP _ _ _ _ Eu Me)Hu).
- intros en v Step Me He Lk Wv;unfold no_account in Wv;subst v;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
refine(pays_seq empty_root en _ _ _ _ _(small_alive rb e en root_none Q1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ en))Me He)_ _).
+ intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V & G);unfold empty_root;rewrite G;exact V.
+ intros u Eu _;exfalso;refine(guard_taken en _ _(n2w 1)u _ _ Eu).
* cbn[eval lookup_kvar];rewrite Lk;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end.
* intro Bad;apply(f_equal w2n)in Bad;change (1=0) in Bad;discriminate Bad.
Qed.
Theorem YhrI B e:walk_facts B e ->(forall w,reached B e worldb w ->YbgB w) ->Yfp lean_rate B e Yced.
Proof.
intros W Here ps body sh D w vs Aw M H Lo Sh Rg;cbn[fst snd Yced]in *.
assert(D1:exists p sh1,FLOOKUP Yi(strlit "ws_get_storage")=Some(p,(worldb,sh1)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D1 as(p1 & sh1 & D1);rewrite D1 in D;injection D as _ <- _.
pose proof(Here w Aw)as Lf;pose proof(walk_facts_at _ _ _ _ W Aw)as Ww;pose proof Ww as(Given & Pre & Hot).
pose proof heads as(_ & _ & _ & P1 & _);pose proof gain_fits as(_ & G2).
assert(R0:reached worldb w(DecCall(strlit "root")One(strlit "ws_storage_root_of")read_args read_mid)w)by(rewrite <-read_shape;apply reached_root).
change(YhV lean_rate w worldb Yd58).
set(wb:=worldb)in R0,Ww,Given,Pre,Hot,Aw;rewrite read_shape in P1;rewrite read_shape.
refine(YBy C w _ _ _(pays_done(fun _ _=>True)w _ _ 0(pays_call empty_root(fun _ _=>True)w _ _ _ _ _(500+leaf_price) (kept_gain-101)mid_fee(200+self_fee)0 M _ _ _ _ _))_);[| | |lia|lia|change Yd58 with(800+leaf_price+self_fee);lia].
- intros b ls rt En;pose proof(Qij.lookup_body w _ _ _ _ _ _ _ _(proj1 M)En root_known)as Eb.
pose proof(walk_facts_at _ _ _ _ Ww(reached_child _ _ _ _ _ _ R0(bound_run _ _ _ _ _ w b ls rt En)))as Wb;subst b.
exact(pays_called _ _ _ _ _(root_pays _ Wb M H(YdDm w _ Lf eq_refl))).
- intros en Step Me He;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
pose proof(ReadFix.tail_paid wb w Hot)as P;rewrite mid_shape in P.
refine(Ybnp C en read_mid mid_fee _).
refine(Q5l.YPG witness_rate C en read_mid mid_fee _ _ Me He(P en Re Me He));
[apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
- intros en v Step Me He Lk Wv;pose proof(reached_child _ _ _ _ _ _ R0 Step)as Re.
exact(pays_alive _ _ _ _ _(empty_read wb w en v Re Me He Lk Wv) (fun _ _ _=>I)).
Qed.
End Read.
End ReadLiveFix.

Module StorageFix.
Import string mlstring panLang ffi Submission QJ9.
Import lemmas asm Q9J panSem panProps.
Import extra.
Import Classical words.
Import QIB QmL.
Import Basic finite_map alist alignment.
Import option SourceAllocation list rich_list.
Import Qex.
Import Qk8 QTe pan_commonProps Ast HostMemory GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import Q3E.
Import Q3Y QIA QKe QKE.
Import QaaI Base Lia List.
Import Qyy QUx QE5 Qade QxZ.
Import QNZ QaEP Qxt Qaln Qay QaH.
Import QN QT QJ Qi2 QwZ QuR.
Import QQ Qh4 Qts Qqg Qnj Qyk QDV Q1e.
Import Qaxj QDW QaBt QaRy Qazz Qa3H QaXs QauA.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations Qt5 QaTv QaB7 QaGo Qbs4 Qbqt Qao5 QaHe QauA Qbd4 Qbvt string mlstring.
Import panLang ffi Submission QJ9 lemmas.
Import asm Q9J panSem panProps.
Import extra.
Import Classical words.
Import QIB QmL.
Import Basic finite_map alist alignment option SourceAllocation.
Import list rich_list Qex.
Import Qk8 QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE.
Import Observations SourceSemantics SubmissionModel QG.
Import Q3E Q3Y.
Import QIA QKe QKE.
Import QaaI Base Lia List.
Import Qyy QUx QE5 QxZ Qade Qay QaH.
Import QN QT QJ Qi2.
Import QwZ QuR QQ Qh4 Qts Qqg Qnj Qyk.
Import QDV Q1e Qaxj QDW Qazz QNZ QaEP Qa3H Qa6h Qbd3 Qbyj.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QcAo QbMq QcAp QcQ6 Qcon Qa1x QcoB QcAq QaHe QaTv QauA Qbqv Qao5.
Import QxZ QcAn QcQ7 QceF QcRa LiveTable SetFix SlabFix SubFix MarkFix ReadLiveFix.
Lemma copy_hold {F} root(start:state 64 F):Yfp lean_rate root start Qcz3.copy_row.
Proof.
intros ps body sh D s vs At M H L S R.
pose proof(QaQR.Yacq F ps body sh D)as Q.
assert(B:Qh4.floor_ok body=true).
{ assert(J:option_map(fun d=>Qh4.floor_ok(fst(snd d)))(FLOOKUP Yi(strlit "memcpy"))=Some true)
 by(vm_cast_no_check(eq_refl(Some true))).
 change(FLOOKUP Yi(strlit "memcpy")=Some(ps,(body,sh)))in D.
 rewrite D in J;exact(f_equal (fun o=>match o with Some b=>b|None=>false end) J). }
refine(YW6 lean_rate _ _ _ B M H _).
intros r t k;exact(Q s r t k M).
Qed.
Definition account_slab_row:YeT:=(Qazz.gao,([Qnj.top],SlabFix.slab_account_fee)).
Definition push_row:YeT:=Eval vm_compute in(strlit "stack_push",([Qnj.top],sub_fee(strlit "stack_push") [Qnj.top] (with_rows[Qcz3.copy_row]))).
Lemma push_checked:sub_ok push_row(with_rows[Qcz3.copy_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst.
Definition empty_copy:YeT:=(strlit "memcpy",([top;top;(0,0)],38)).
Lemma empty_copy_ok {F} root(start:state 64 F):Yfp lean_rate root start empty_copy.
Proof.
intros ps body sh D s vs At M H Loc Sh Rg.
unfold empty_copy in D,Rg|-*;cbn[fst snd]in D,Rg|-*.
rewrite Qa0I.YcMi in D;injection D as <- <- _.
pose proof(List.Forall2_length Rg)as Ln.
destruct vs as[|x[|y[|z[|a rest]]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? _ R2];inversion_clear R2 as[|? ? ? ? L _].
assert(Wz:exists w,z=ValWord w).
{ pose proof(f_equal(fun l=>List.nth 2 l panLang.One)Sh)as Q;cbn in Q;destruct z as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct Wz as(w & ->);change(0<=w2n w /\ w2n w<=0)in L;assert(Z:w2n w=0)by lia.
refine(YW6 lean_rate _ _ _ _ M H _);[vm_cast_no_check(eq_refl true)|].
pose proof(Qyy.YdF7 s w M ltac:(unfold QU.Ya;rewrite Loc;reflexivity) ltac:(rewrite Z;unfold Qyy.wrap;lia))as W.
rewrite Z in W;exact W.
Qed.
Definition jset_row:YeT:=Eval vm_compute in (strlit "jset",([top;top;top],sub_fee(strlit "jset")[top;top;top](with_rows[empty_copy;Qcz3.copy_row;set_only_row]))).
Definition jset_put_row:YeT:=Eval vm_compute in(strlit "set_storage",([top;top;top],sub_fee(strlit "set_storage") [top;top;top] (with_rows[account_slab_row;jset_row]))).
Lemma jset_checked:sub_ok jset_row(with_rows[empty_copy;Qcz3.copy_row;set_only_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma jset_put_checked:sub_ok jset_put_row(with_rows[account_slab_row;jset_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Abbreviation storb:=(Yh guestFn_stor_lookup).
Local Abbreviation hasb:=(Yh guestFn_htab_has).
Local Abbreviation isb:=(Yh guestFn_is_warm_storage_key).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation loadb:=(Yh guestFn_op_sload).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation jsetb:=(Yh guestFn_jset).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Local Abbreviation top:=(0,18446744073709551615).
Local Abbreviation YfaL:=(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in
lwalk lean_rate T X P(low_high T X P)200[]YdZr).
Definition YdZp:N:=Eval vm_compute in match YfaL with Some n=>n|None=>0 end.
Definition YfaK:N:=Eval vm_compute in YI storb+(get_60+YdZp).
Definition YdaS:YeT:=(strlit "stor_lookup",([top;top;top],YfaK)).
Definition has_row:YeT:=(strlit "htab_has",([top;top],has_60)).
Definition test_row:YeT:=Eval vm_compute in(strlit "is_warm_storage_key",([top;top],sub_fee(strlit "is_warm_storage_key") [top;top] (with_rows[has_row]))).
Definition YcrP:YeT:=Eval vm_compute in(strlit "get_storage_original",([top;top],sub_fee(strlit "get_storage_original") [top;top] (with_rows[has_row;YdaS;rec_row;Yced]))).
Local Abbreviation YeHg:=(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in
lwalk lean_rate T X P(with_rows[YdaS;rec_row;Yced] (low_high T X P))200[]get_tail).
Definition YdE4:N:=Eval vm_compute in match YeHg with Some n=>n|None=>0 end.
Definition YeHe:N:=Eval vm_compute in YI getb+(key_fee+(1+(mark_fee+YdE4))).
Definition Yb23:YeT:=(strlit "get_storage",([top;top],YeHe)).
Definition YbJC:YeT:=Eval vm_compute in(strlit "op_sstore",([],sub_fee(strlit "op_sstore") [] (with_rows[test_row;key_row;YcrP;jset_put_row;Yb23]))).
Definition YbJB:YeT:=Eval vm_compute in(strlit "op_sload",([],sub_fee(strlit "op_sload") [] (with_rows[push_row;test_row;key_row;Yb23]))).
Lemma Yllj:opt_is YfaL YdZp=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yjys:opt_is YeHg YdE4=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ylxr:sub_ok test_row(with_rows[has_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yjyl:sub_ok YcrP(with_rows[has_row;YdaS;rec_row;Yced])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yjyp:sub_ok YbJC(with_rows[test_row;key_row;YcrP;jset_put_row;Yb23])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yjyh:sub_ok YbJB(with_rows[push_row;test_row;key_row;Yb23])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yjye:YI getb+(key_fee+((1+(mark_fee+YdE4))-lean_rate*0))<=YeHe.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma Ylli:YI storb+(get_60+YdZp)=YfaK.
Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg Qts.walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid YIQ.
Lemma Yf5I {F}(root:prog 64)(start:state 64 F):(forall u,reached root start hasb u ->set_ok u) ->Yfp lean_rate root start has_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd has_row]in *.
assert(Ds:FLOOKUP Yi(strlit "htab_has")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(hasb,panLang.One)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Ds in D;injection D as <- <- _.
destruct(Ok s At)as(hp & r & Rd);exact(YgOe lean_rate s hp r Rd H).
Qed.
Lemma Yhbf {F}(root:prog 64)(start:state 64 F):walk_facts root start ->(forall u,reached root start storb u ->Yc0i u) ->Yfp lean_rate root start YdaS.
Proof.
intros W Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd YdaS]in *.
assert(Ds:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",panLang.One);(strlit "addr",panLang.One);(strlit "key",panLang.One)],(storb,Comb[panLang.One;panLang.One])))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Ds in D;injection D as <- <- _.
pose proof(walk_facts_at root start storb s W At)as(Given & Pre & Hot).
rewrite <-Ylli.
assert(Rl:reached storb s(DecCall(strlit "m")(Comb[panLang.One;panLang.One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]YdZr)s)by(rewrite <-stor_shape;apply reached_root).
rewrite stor_shape.
apply(Y7f lean_rate);[exact M| |].
- intros b ls rt En;destruct(Ok s At b ls rt En)as(-> & hp & r & Rd);exact(Ybw9 lean_rate _ hp r Rd H).
- intros en Step Me He _.
pose proof(opt_is_some _ _ Yllj)as Tf;cbv zeta in Tf.
exact(YJW lean_rate _ _ _ _ storb s(op_rows_hold storb s more_extras Given) (op_loops_hold _ _) (few_paid_hold storb s Given Pre Hot)
(low_high_hold storb s Given Pre Hot)200 YdZr[]YdZp en Tf(reached_child _ _ _ _ _ _ Rl Step)Me He(knows_none _ en)).
Qed.
Theorem Yjyd {F} (root:prog 64) (start:state 64 F):walk_facts root start ->
(forall e,reached root start getb e ->Ybw8 e) ->(forall e,reached root start getb e ->Ybjm getb e) ->
(forall e u,reached root start getb e ->reached getb e storb u ->Yc0i u) ->Yfp lean_rate root start Yb23.
Proof.
intros W Rd Wo Ou ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd Yb23]in *.
assert(D0:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getb,Comb[One;One;One;One])))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite D0 in D;injection D as <- <- <-.
destruct(Rd s At)as(Mark & Rec).
pose proof(walk_facts_at root start getb s W At)as Wg;pose proof Wg as(Given & Pre & Hot).
pose proof(op_rows_hold getb s more_extras Given)as Ts.
refine(YBy _ _ _ _ _ _ Yjye).
assert(Kn:knows s[(strlit "addr",top);(strlit "key",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Yic _ _)in Q;[injection Q as <-;apply top_ranged|]);discriminate Q. }
assert(Rl:reached getb s(DecCall(strlit "k")One(strlit "sk_make")two_vars(Seq(panLang.Call(Some(None,None))(strlit "htab_set")mark_args)get_tail))s)by(rewrite <-get_layout;apply reached_root).
rewrite get_layout.
pose proof(opt_is_some _ _ key_fee_ok)as Kf;unfold key_walk in Kf.
match type of Kf with context [op_rows ?m ?fn ?args] => destruct (op_rows m fn args) as [[a1 ret]|] eqn:Tq end;[|try rewrite Tq in Kf;discriminate Kf];try rewrite Tq in Kf;cbn[option_map fst]in Kf;injection Kf as Ka.
apply(YaiD lean_rate 0);[exact M|exact H| |exact key_flat|intros;lia|].
- intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1 & V & L & _);rewrite(proj1 M)in L.
rewrite <-Ka.
assert(Tq2:op_rows more_extras(strlit "sk_make") (List.map(range[(strlit "addr",top);(strlit "key",top)])two_vars)=Some(a1,ret)).
{ rewrite <-Tq;f_equal;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. }
exact(proj1(Yabj getb s(op_rows more_extras)Ts(strlit "sk_make")two_vars a1 ret _ vs1 b1 ls1 rt1 s[(strlit "addr",top);(strlit "key",top)]r t k Tq2
(reached_child _ _ _ _ _ _ Rl(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)).
- intros en Step Me He _.
pose proof(reached_child _ _ _ _ _ _ Rl Step)as Re.
assert(Mk:forall b ls rt,QJ.entry_call en(strlit "htab_set")mark_args b ls rt ->set_ok(set_locals ls(dec_clock en))).
{ destruct(bound_exit _ _ _ _ _ _ _ Step ltac:(intros b0 ls0 rt0 En0;rewrite(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En0 YDB);discriminate))as(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & ->).
exact(Mark z1 _ _ b1 ls1 rt1 v1 En1 Run1 eq_refl). }
apply YAA;[exact(mark_alive en Me He Mk)|intros u Eu Hu].
pose proof(opt_is_some _ _ Yjys)as Tf;cbv zeta in Tf.
refine(YJW lean_rate _ _ _ _ getb s Ts(op_loops_hold _ _) (few_paid_hold getb s Given Pre Hot)_ 200 get_tail[]YdE4 u Tf
(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu)) (YP _ _ _ _ Eu Me)Hu(knows_none _ u)).
unfold with_rows;apply List.Forall_app;split;[|exact(low_high_hold getb s Given Pre Hot)].
constructor;[exact(Yhbf getb s Wg(fun u=>Ou s u At))|constructor;[|constructor;[exact(YhrI getb s Wg(Wo s At))|constructor]]].
assert(D3:exists p sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(p,(recb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D3 as(p3 & s3 & D3).
refine(sub_row getb s rec_row _ p3 recb s3 Wg D3 rec_checked _);intros m Am.
constructor;[|constructor];exact(set_row_holds recb m(fun w Aw=>Rec m w Am Aw)).
Qed.
Section Rows.
Context {F:Type}(root:prog 64)(z:state 64 F).
Lemma Yhhz:walk_facts root z ->(forall e,reached root z isb e ->Yd10 e) ->Yfp lean_rate root z test_row.
Proof.
intros W Te.
assert(D:exists p sh,FLOOKUP Yi(strlit "is_warm_storage_key")=Some(p,(isb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end);destruct D as(p & sh & D).
refine(sub_row root z test_row _ p isb sh W D Ylxr _);intros e Ae.
constructor;[|constructor];exact(Yf5I isb e(fun u=>Ylxt e u(Te e Ae))).
Qed.
Lemma Yjym:walk_facts root z ->(forall e,reached root z origb e ->YbRv e) ->(forall e,reached root z origb e ->Ybjm origb e) ->
(forall e m u,reached root z origb e ->reached origb e recb m ->reached recb m(Yh guestFn_htab_set)u ->set_ok u) ->Yfp lean_rate root z YcrP.
Proof.
intros W Ta Wo Orig.
assert(D:exists p sh,FLOOKUP Yi(strlit "get_storage_original")=Some(p,(origb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end);destruct D as(p4 & s4 & D4).
assert(D:exists p sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(p,(recb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end);destruct D as(p3 & s3 & D3).
refine(sub_row root z YcrP _ p4 origb s4 W D4 Yjyl _);intros e Ae.
pose proof(walk_facts_at _ _ _ _ W Ae)as We.
constructor;[exact(Yf5I origb e(fun u=>YjWo e u(Ta e Ae)))|].
constructor;[exact(Yhbf origb e We(fun u=>YjWr e u(Ta e Ae)))|].
constructor;[|constructor;[exact(YhrI origb e We(Wo e Ae))|constructor]].
refine(sub_row origb e rec_row _ p3 recb s3 We D3 rec_checked _);intros m Am.
constructor;[|constructor];exact(set_row_holds recb m(fun u Au=>Orig e m u Ae Am Au)).
Qed.
Lemma Yglq:walk_facts root z ->Ybw7 root z ->(forall e,reached root z getb e ->Ybjm getb e) ->(forall e,reached root z getb e ->Ye5A e) ->Yfp lean_rate root z Yb23.
Proof. intros W Rd Wo Se;exact(Yjyd root z W Rd Wo(fun e u Ae=>get_outer e u(Se e Ae))). Qed.
End Rows.
Theorem Yjyg {F}(root:prog 64)(start:state 64 F):walk_facts root start ->
(forall z,reached root start loadb z ->Yc4j loadb z /\(forall e,reached loadb z getb e ->Ybjm getb e)) ->
(forall z,reached root start loadb z ->Ybuh loadb z) ->Yfp lean_rate root start YbJB.
Proof.
intros W Rd Lk.
assert(D1:exists p sh,FLOOKUP Yi(strlit "op_sload")=Some(p,(loadb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
assert(D2:exists p sh,FLOOKUP Yi(strlit "warm_storage_key")=Some(p,(wskb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D1 as(p1 & s1 & D1),D2 as(p2 & s2 & D2).
refine(sub_row root start YbJB _ p1 loadb s1 W D1 Yjyh _);intros z Az.
pose proof(walk_facts_at _ _ _ _ W Az)as Wz;destruct(Rd z Az)as((Key & Get) & Wo);destruct(Lk z Az)as(Te & _ & Se).
constructor.
{ assert(Dp:exists p sh,FLOOKUP Yi(strlit "stack_push")=Some(p,(Yh guestFn_stack_push,sh)))by(apply body_decl;vm_cast_no_check(eq_refl(Some(Yh guestFn_stack_push)))).
destruct Dp as(pp & sp & Dp).
refine(sub_row loadb z push_row _ pp _ sp Wz Dp push_checked _);intros e Ae.
constructor;[apply copy_hold|constructor]. }
constructor;[exact(Yhhz loadb z Wz Te)|constructor;[|constructor;[exact(Yglq loadb z Wz Get Wo Se)|constructor]]].
refine(sub_row loadb z key_row _ p2 wskb s2 Wz D2 key_checked _);intros e Ae.
constructor;[|constructor];exact(set_row_holds wskb e(fun u Au=>Key e u Ae Au)).
Qed.
Theorem Yjyo {F} (root:prog 64) (start:state 64 F):walk_facts root start ->
(forall z,reached root start storeb z ->Yb76 storeb z) ->(forall z,reached root start storeb z ->YcxT storeb z) ->
(forall z,reached root start storeb z ->slab_put storeb z) ->(forall z,reached root start storeb z ->Ybw7 storeb z) ->
(forall z,reached root start storeb z ->ready_put_jsets storeb z) ->(forall z,reached root start storeb z ->YdPZ storeb z) ->
(forall z,reached root start storeb z ->Ybuh storeb z) ->Yfp lean_rate root start YbJC.
Proof.
intros W Rd Rp Rs Rg Rj Wo Lk.
assert(D1:exists p sh,FLOOKUP Yi(strlit "op_sstore")=Some(p,(storeb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
assert(D2:exists p sh,FLOOKUP Yi(strlit "warm_storage_key")=Some(p,(wskb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
assert(D3:exists p sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(p,(recb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
assert(D4:exists p sh,FLOOKUP Yi(strlit "get_storage_original")=Some(p,(origb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
assert(D5:exists p sh,FLOOKUP Yi(strlit "set_storage")=Some(p,(putb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
assert(D6:exists p sh,FLOOKUP Yi(strlit "jset")=Some(p,(jsetb,sh)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D6 as(p6 & s6 & D6).
destruct D1 as(p1 & s1 & D1),D2 as(p2 & s2 & D2),D3 as(p3 & s3 & D3),D4 as(p4 & s4 & D4),D5 as(p5 & s5 & D5).
refine(sub_row root start YbJC _ p1 storeb s1 W D1 Yjyp _);intros z Az.
pose proof(walk_facts_at _ _ _ _ W Az)as Wz;destruct(Rd z Az)as(Key & Orig);pose proof(Rp z Az)as Put;destruct(Lk z Az)as(Te & Ta & Se).
constructor;[exact(Yhhz storeb z Wz Te)|];constructor;[|constructor;[|constructor;[|constructor;[|constructor]]]].
- refine(sub_row storeb z key_row _ p2 wskb s2 Wz D2 key_checked _);intros e Ae.
constructor;[|constructor];exact(set_row_holds wskb e(fun u Au=>Key e u Ae Au)).
- exact(Yjym storeb z Wz Ta(proj2(Wo z Az))Orig).
- refine(sub_row storeb z jset_put_row _ p5 putb s5 Wz D5 jset_put_checked _);intros e Ae.
destruct(walk_facts_at _ _ _ _ Wz Ae)as(G5 & P5 & H5).
constructor;[exact(slab_account_row putb e G5 P5 H5(both_reads _ _(Put e Ae) (Rs z Az e Ae)))|constructor;[|constructor]].
refine(sub_row putb e jset_row _ p6 jsetb s6(walk_facts_at _ _ _ _ Wz Ae)D6 jset_checked _);intros j Aj.
constructor;[apply empty_copy_ok|].
constructor;[exact(copy_hold jsetb j)|constructor;[|constructor]];exact(set_row_holds jsetb j(fun u Au=>Rj z Az e Ae j u Aj Au)).
- exact(Yglq storeb z Wz(Rg z Az) (proj1(Wo z Az))Se).
Qed.
End StorageFix.

Module ScanRoundFix.
Import string mlstring panLang ffi Submission QSz lemmas asm.
Import panProps extra.
Import Classical.
Import words.
Import Basic finite_map alist.
Import alignment option SourceAllocation list rich_list Qaj.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import QaaI.
Import Base Lia List.
Import QNZ Qaa.
Import Qgl QQ Qa1 Qarj ListNotations Q1e.
Import QJ Qnj QDW QGk Qgi.
Import Parameters panSem Qbs5 LiveTable.
Open Scope N_scope.
Open Scope hol_string_scope.
Theorem scan_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s) [scan_row]).
Proof.
apply(YaKA 3).
refine(Yb9 _ _ _ covered_ground_holds).
intros input ctxt s0 k(D & _ & B & U & P & _)Late s t At Run.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
constructor;[|constructor].
refine(scan_alive lean_rate YU s _);intros z Rz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
refine(scan_entry_arenas(set_clock k s0)z 1 M B U P Az _).
pose proof(late_start _ _ _(late_everywhere 3 s0 k Late _ z Az));lia.
Qed.
End ScanRoundFix.

Module ChildFix.
Import QU QT.
Import Parameters.
Import string mlstring panLang ffi Submission.
Import QOT QSz QTl lemmas asm.
Import Q9J Q4e Q0Z panSem panProps.
Import extra.
Import Classical words.
Import Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qk8 QTe pan_commonProps Ast HostMemory GasLimit Challenge.
Import NatE Observations SourceSemantics SubmissionModel.
Import Q3E.
Import Q3Y QuR QV6 Qh4 QIA.
Import QKe QDV QKE QnC QaaI Base QN.
Import Qnj Lia List Qi2.
Import Qyy QUx.
Import Qade Q1e QNZ QaHd QaEP Qaxj QaRy Qazz.
Import QaGo Qbi3 Qbmz LiveTable ReadRowsFix SlabFix QWR Qyk QxZ QDW Qts.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst QaH.source_work.
Definition literal_zero:YeT:=(strlit "memzero",([(0,2^64-1);(0,280)],36+65*(280/8+7))).
Lemma literal_zero_ok {F} root(start:state 64 F):Yfp lean_rate root start literal_zero.
Proof.
intros ps body sh D s vs At M H Loc Sh Rg;unfold literal_zero in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite Qa0I.YbBt in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_memzero=body)as E2.
rewrite <-E1 in Loc,Sh;rewrite <-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz & ->);destruct R2 as(_ & Le);cbn[snd]in Le.
refine(YW6 lean_rate _ _ _ _ M H _);[vm_cast_no_check(eq_refl true)|].
intros r t k E Nt W.
refine(N.le_trans _ _ _(YbuB s sz M _ _ r t k E Nt W) (Qa0I.short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.

Lemma zero_hold {F} root(start:state 64 F):Yfp lean_rate root start QbIC.zero_row.
Proof.
intros ps body sh D s vs At M H L S R.
pose proof(QaQR.zero_bound F ps body sh D)as Q.
assert(B:Qh4.floor_ok body=true).
{ assert(J:option_map(fun d=>Qh4.floor_ok(fst(snd d)))(FLOOKUP Yi(strlit "memzero"))=Some true)
 by(vm_cast_no_check(eq_refl(Some true))).
 change(FLOOKUP Yi(strlit "memzero")=Some(ps,(body,sh)))in D.
 rewrite D in J;exact(f_equal (fun o=>match o with Some b=>b|None=>false end) J). }
refine(YW6 lean_rate _ _ _ B M H _).
intros r t k;exact(Q s r t k M).
Qed.
Lemma memory_rows_hold {F} root(start:state 64 F):
 List.Forall(Yfp lean_rate root start)[QbIC.copy_row;QbIC.zero_row].
Proof. constructor;[exact(StorageFix.copy_hold root start)|constructor;[apply zero_hold|constructor]]. Qed.
Lemma set_paid {F} root(start:state 64 F):Yfp lean_rate root start SignerFix.htab_set_row.
Proof. exact(Yag9 _ _ _ _(SignerFix.htab_set_paid root start)). Qed.
Definition clear_row:YeT:=(strlit "destroy_storage",([top],Q0Z.Yqd)).
Lemma clear_paid {F} root(start:state 64 F):List.Forall(Ycg root start)more_extras ->
 Yfp lean_rate root start clear_row.
Proof.
intro G;assert(P:Ycg root start(strlit "destroy_storage",Q0Z.Yqd))by exact(List.Forall_inv G).
intros ps body sh D s vs At M H _ _ _.
assert(B:Qh4.floor_ok body=true).
{ assert(J:option_map(fun d=>Qh4.floor_ok(fst(snd d)))(FLOOKUP Yi(strlit "destroy_storage"))=Some true)
 by(vm_cast_no_check(eq_refl(Some true))).
 change(FLOOKUP Yi(strlit "destroy_storage")=Some(ps,(body,sh)))in D.
 rewrite D in J;exact(f_equal (fun o=>match o with Some b=>b|None=>false end) J). }
refine(YW6 lean_rate _ _ _ B M H _);intros r t k;exact(P ps body sh D s r t k At M).
Qed.
(* Rebuild the child-entry rows after substituting the bounded deletion,
   jumpdest, memory, and table operations. Keep kind 2 separate from kind 1. *)
Definition plan:=Eval vm_compute in
 List.app (List.map(fun f=>(strlit f,tops f))
 ["record_pre_state_read";"warm_address";"jset";"set_account";"destroy_account";"modify_state_commit";
 "mark_account_created";"get_pre_state_account_optional";"get_account_optional";"get_account";
 "is_account_alive";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";
 "extend_memory";"stack_push";"emit_transfer_log";"msg_new_scratch";"child_message";"frame_new";"frame_open"])
 (List.app [(strlit "set_retdata",[top;(0,0)])] (List.app YasK Y5b)).
Definition children T X P:=CopyLive.Yko lean_rate T X P 200 plan
 (literal_zero::clear_row::SignerFix.htab_set_row::Qbs5.scan_row::QbIC.copy_row::QbIC.zero_row::low_base T X P).
Local Opaque CopyLive.lwalk CopyLive.Yko Q1e.lwalk Qts.walk op_rows op_loops few_paid low_base.
Lemma children_hold {F} root(start:state 64 F):
 List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
 Yfq witness_rate root start(QnC.Ydb Yh9) ->Yfp lean_rate root start Qbs5.scan_row ->
 List.Forall(Yfp lean_rate root start)
 (children(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intros Given Pre Hot Scan;unfold children;apply CopyLive.YCb;
 [exact(op_rows_hold _ _ _ Given)|apply op_loops_hold|exact(few_paid_hold _ _ Given Pre Hot)|].
constructor;[apply literal_zero_ok|].
constructor;[exact(clear_paid _ _ Given)|constructor;[exact(set_paid _ _)|constructor;[exact Scan|]]].
constructor;[exact(StorageFix.copy_hold _ _)|constructor;[apply zero_hold|exact(low_base_hold _ _ Given Pre Hot _ Given)]].
Qed.
End ChildFix.

Module CreateFix.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps.
Import SourceSemantics Ast QaH QT QN.
Import Qnj QJ Qaa.
Import alist Qts QDW.
Open Scope N_scope.
Import string mlstring panLang ffi Submission lemmas.
Import asm Q9J panSem panProps.
Import extra.
Import Classical words.
Import QmL Qa3 Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import Qao.
Import QKE QaaI Base Lia List.
Import QUx Qade.
Import Qaqe Qath QNZ QaEP Qaa QaH.
Import QN QT QJ.
Import Qt9 Qts Qnj Q1e Qaxj QDW.
Import QaRy Qazz Qa3H.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QDW Q1e QJ Qnj QaGo Qa3 Qts Qc5 panSem.
Local Opaque evaluate Yi source_work.
Import Qb7c LiveTable SlabFix SubFix.
Local Abbreviation crb:=(Yh guestFn_op_create).
Definition slab_inner:YeT:=(gao,([top],slab_account_fee)).
Definition slab_row:YeT:=Eval vm_compute in(strlit "get_account",([top],sub_fee(strlit "get_account") [top] (with_rows[slab_inner]))).
Lemma slab_row_checked:sub_ok slab_row(with_rows[slab_inner])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Abbreviation create_walk:=(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in spine lean_rate T X P(ChildFix.children T X P)slab_row 60[]crb).
Definition create_fee:=Eval vm_compute in match create_walk with Some n=>n|None=>0 end.
Local Opaque ChildFix.children CopyLive.Yko CopyLive.lwalk.
Lemma create_checked:Yg1 create_walk create_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition create_row:YeT:=(strlit "op_create",([],create_fee)).
Theorem create_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Yfp lean_rate root start Qbs5.scan_row ->
(forall z,reached root start crb z ->forall key sh args q y b ls rt,lreach crb z(DecCall key sh(strlit "get_account")args q)y ->
QJ.entry_call y(strlit "get_account")args b ls rt ->slab_reads b(set_locals ls(dec_clock y))) ->
Yfp lean_rate root start create_row.
Proof.
intros W Scan Rd ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd create_row]in *.
assert(D0:exists p sh0,FLOOKUP Yi(strlit "op_create")=Some(p,(crb,sh0)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D0 as(p0 & s0 & D0);rewrite D0 in D;injection D as <- <- <-.
pose proof(walk_facts_at root start crb s W At)as Wg;pose proof Wg as(Given & Pre & Hot).
pose proof(op_rows_hold crb s more_extras Given)as Ts.
assert(S2:Yfp lean_rate crb s Qbs5.scan_row)
by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
refine(spine_ok lean_rate(op_rows more_extras)op_loops _ _ slab_row crb s Ts(op_loops_hold _ _) (few_paid_hold crb s Given Pre Hot) (ChildFix.children_hold crb s Given Pre Hot S2)_
60 crb[]create_fee s(YhP _ _ create_checked) (lr0 _ _)M H(knows_none _ s)).
intros key sh0 args q y b ls rt L En;change(fst slab_row)with(strlit "get_account")in L,En.
assert(Here:YJ(DecCall key sh0(strlit "get_account")args q)(strlit "get_account")args)by(split;reflexivity).
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here En)as Rb.
pose proof(walk_facts_at crb s b _ Wg Rb)as Wb;pose proof(Rd s At key sh0 args q y b ls rt L En)as Rs.
assert(D1:exists p sh1,FLOOKUP Yi(strlit "get_account")=Some(p,(Yh guestFn_get_account,sh1)))by(apply body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D1 as(p1 & s1 & D1).
refine(sub_row b _ slab_row _ p1 _ s1 Wb D1 slab_row_checked _);intros m Am.
destruct(walk_facts_at b _ _ m Wb Am)as(G1 & P1 & H1).
constructor;[|constructor].
exact(slab_account_row _ m G1 P1 H1(fun e Ae=>Rs e(Yn _ _ _ _ _ _ Am Ae))).
Qed.
End CreateFix.

Module CreateReadyFix.
Import string mlstring panLang ffi Submission QTl lemmas asm.
Import Qaa8 Q0Z panSem panProps.
Import extra.
Import Classical words.
Import QVi Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge.
Import NatE Observations SourceSemantics SubmissionModel QG.
Import QB9 QJv QLq QaaI Qael Q1d Base.
Import Lia List.
Import Qaqe QNZ QaHd QaH.
Import QN QT QJ Qgi Qgl.
Import Qt9 Qnj Qa1 Q3g Q1e QDW.
Import Qarj Qa2x.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QDW Q1e QJ Qnj Qa2x QcQU Qb7c panSem.
Local Opaque evaluate Yi guestAst source_work.
Import LiveTable CreateFix.
Theorem Yidl:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s) [create_row]).
Proof.
intros Sm Given;apply(YaKA 3).
refine(Yb9 _ _ _(YaI _ _(YaI _ _ ScanRoundFix.scan_in_rounds YkVb)(YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe))).
intros input ctxt s0 k((Scan & Rd) & ((G & Pair) & Site & _) & E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(create_alive YU s(conj Gm(conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (List.Forall_inv(Scan s t At Run))_).
intros z Rz key sh args q y b ls rt L En;exact(Rd Late s At z Rz key sh args q y b ls rt L En).
Qed.
End CreateReadyFix.

Module ReadyFix.
Import string mlstring panLang ffi Submission QJ9 QTl lemmas.
Import asm Qaa8 Q0Z panSem panProps.
Import extra.
Import Classical words.
Import QIB QVi Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge.
Import NatE Observations SourceSemantics SubmissionModel QG.
Import QB9 QJv QLq QaaI Qael Q1d Base.
Import Lia List Qyy QUx.
Import Qade QNZ QaHd Qaln QaH.
Import QN QT QJ QwZ QuR.
Import Qgi Qgl Qt9 Qts Qnj Qa1.
Import Qyk Q3g Q1e Qaxj QDW Qarj Qa2x QaXs QauA.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QaTv Qbs4 QauA Qbvt string mlstring panLang ffi Submission.
Import QJ9 QTl lemmas asm Qaa8.
Import Q0Z panSem panProps extra.
Import Classical words.
Import QIB QVi.
Import Basic finite_map alist alignment option SourceAllocation list.
Import rich_list pan_commonProps.
Import Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import QB9 QJv QLq.
Import QaaI Qael Q1d Base Lia List.
Import Qyy QUx Qade QaH.
Import QN QT QJ QwZ QuR Qgi.
Import Qgl Qt9 Qts Qnj Qa1 Qyk Q3g.
Import Q1e Qaxj QDW Qarj QNZ QaHd Qa2x.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QaTv QauA Qbqv QcQ7 QcAp QceF QdU9 QdVa.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg Qts.walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid YIQ.
Import LiveTable StorageFix.
Theorem Yjyr:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s) [YbJC]).
Proof.
intros Sm Given;apply(YaKA 3).
refine(Yb9 _ _ _(YaI _ _(YaI _ _ YkVo YkVs) (YaI _ _(YaI _ _(YaI _ _ Ye28 Ye26) (YaI _ _ rounds_put_slab(YaI _ _ Ye25 rounds_jsets))) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe)))).
intros input ctxt s0 k((Lk & Wo) & ((Rd & Rp) & Rs & Rg & Rj) & ((G & Pair) & Site & _) & E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(Yjyo YU s(conj Gm(conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)))_ _ _ _ _ _ _).
- intros z Rz;exact(Rd Late s At z Rz).
- intros z Rz;exact(Rp Late s At z Rz).
- intros z Rz;exact(Rs Late s At z Rz).
- intros z Rz;exact(Rg Late s At z Rz).
- intros z Rz;exact(Rj Late s At z Rz).
- intros z Rz;exact(Wo Late s At z Rz).
- intros z Rz;exact(Lk Late s At z Rz).
Qed.
Theorem Yjyj:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s) [YbJB]).
Proof.
intros Sm Given;apply(YaKA 3).
refine(Yb9 _ _ _(YaI _ _(YaI _ _ YkVi(YaI _ _ YkVh YkVj)) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe))).
intros input ctxt s0 k((Lk & Rd & Ro) & ((G & Pair) & Site & _) & E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(Yjyg YU s(conj Gm(conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)))_ _).
- intros z Rz;exact(conj(Rd Late s At z Rz)(Ro Late s At z Rz)).
- intros z Rz;exact(Lk Late s At z Rz).
Qed.
End ReadyFix.

Module WholeFix.
Import string mlstring panLang ffi Submission QJ9 QOT.
Import QTl lemmas asm Q9J Qaa8 Q4e.
Import Q0Z panSem panProps extra.
Import Classical words.
Import QIB QVi.
Import Basic finite_map alist.
Import alignment option SourceAllocation list rich_list.
Import Qex QTe pan_commonProps Ast HostMemory.
Import GasLimit Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import Qca Qyh.
Import QB9 QJv QKE QnC QLq QaaI Qael Q1d Base.
Import Lia List Qyy QUx.
Import QxZ Qade Qay QaH Qbp QiU Qor QN.
Import QT QJ Qi2 QwZ QuR Qgi.
Import Qgl QAI QG9 QQ Qt9 QiJ Qh4 Qts Qnj QaK Qa1.
Import Qdi Qac Qyk Q3g Q1e Qaxj QDW Qazz QNZ QaHd QaEP Qa2x QbBE.
Import QPT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations LiveTable StorageFix CreateFix CreateReadyFix.
Definition whole_ranges:list rng:=[(84,84);(85,85);(240,240);(245,245)].
Local Abbreviation whole_most:=(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(fun a=>lwalk lean_rate T X P(StorageFix.YbJC::StorageFix.YbJB::create_row::ChildFix.children T X P)200[(strlit "op",a)]dispatcher)whole_ranges).
Definition whole_flat:=Eval vm_compute in match whole_most with Some n=>n|None=>0 end.
Lemma whole_checked:Yg1 whole_most whole_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition whole_price:=Eval vm_compute in 139+whole_flat.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known Yeg Qts.walk awalk lwalk op_rows op_loops YkZ Ypt Yko grow.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Hypothesis Scan:Yfp lean_rate root start Qbs5.scan_row.
Hypothesis Cr:List.Forall(Yfp lean_rate root start) [create_row].
Hypothesis Ld:List.Forall(Yfp lean_rate root start) [StorageFix.YbJB].
Hypothesis Store:List.Forall(Yfp lean_rate root start) [StorageFix.YbJC].
Lemma whole_alive(s:state 64 F)a:List.In a whole_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->YhV lean_rate s dispatcher whole_flat.
Proof.
intros Ia Site M H Kn.
destruct(YQJ _ _ _ a(YhP _ _ whole_checked)Ia)as(j & Q & Le);cbv beta zeta in Q.
exact(YBy _ _ _ _ _(YJW _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (List.Forall_cons _(List.Forall_inv Store) (List.Forall_cons _(List.Forall_inv Ld) (List.Forall_cons _(List.Forall_inv Cr) (ChildFix.children_hold root start Given Pre Hot Scan))))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem whole_round s t k b0 i0:reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
~YbM s t k ->List.In(w2n b0) [84;85;240;245] ->YAM s t b0 i0 ->k+lean_rate*room t<=whole_price+lean_rate*room s.
Proof.
intros At M Heap Run W NC In0 Op0.
destruct(Yip _ s t None YamV M Heap Run eq_refl)as[Down Ht].
destruct(Ynt s t k(proj1 M)Run W)as[Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=Ybj(Ya2 s)pc)in *;set(entry:=YaY at_call(w2w b))in *.
destruct(YgY at_call u _ j' (proj1 M)Byte Go J')as(z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YP _ _ _ _ E(M:mapped entry)).
pose proof(YZv YI 3 _ _ YajH(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(Yip _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YavJ Mz Hz Handler eq_refl)). }
destruct Cost as(Cost & r & E & Nt & Rs & Low).
assert(Eb:w2n b=w2n b0).
{ destruct Op0 as(p0 & P0 & F0 & _);exact(Qyh.Yj3 s pc p0 b b0 Pc P0 Byte F0). }
pose proof(In0)as Rg;rewrite <-Eb in Rg.
assert(Pick:exists a,List.In a whole_ranges /\insideb a(w2n b)=true).
{ cbn[List.In]in Rg;destruct Rg as[H|[H|[H|[H|[]]]]];rewrite <-H;[exists(84,84)|exists(85,85)|exists(240,240)|exists(245,245)];(split;[unfold whole_ranges;cbn[List.In];tauto|reflexivity]). }
destruct Pick as(a & Ia & Ha).
pose proof(YlC root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yis root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YfA y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as <-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Yawk a _ Ha). }
destruct(whole_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change whole_price with(139+whole_flat);lia.
Qed.
End Round.
Theorem whole_given:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>whole_split QG.entry_call(set_clock k s0)lean_rate whole_price).
Proof.
intros Sm Given.
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds)) (YaI _ _(YaI _ _ YJe ScanRoundFix.scan_in_rounds)(YaI _ _(Yidl Sm Given) (YaI _ _(ReadyFix.Yjyj Sm Given) (ReadyFix.Yjyr Sm Given)))))).
intros input ctxt s0 k(((G & Pair) & Site & _) & (E & Scan) & Cr & Ld & St)s t j b i At M Heap Run W.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(whole_round YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (List.Forall_inv(Scan s t At Run)) (Cr s t At Run) (Ld s t At Run) (St s t At Run)s t j b i(reached_root _ _)M Heap Run W).
Qed.
End WholeFix.
Module LogFix.
Import lemmas string mlstring panLang asm SourceAllocation extra.
Import pan_commonProps.
Import words alignment Parameters.
Import panSem.
Import panProps.
Import Qaf4 Qbb8.
Import Qce QiU QdP.
Import Qkr QxN QaSl.
Import Classical.
Import Qah ffi Submission.
Import Qnr.
Import QY.
Import Qm5 Qap QaE.
Import Qad Qae Basic.
Import finite_map alist option list rich_list.
Import QaL Qex.
Import Qab.
Import Ast HostMemory.
Import GasLimit Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import QaH QJ Qa1.
Import QiJ.
Import Qh4.
Import Base Qay QN QT QU QQ Qnj.
Import Lia List Qsx Qi2.
Import Qyy.
Import QbVn QbL0 QxZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QceE Qaf4.
Definition limit:N:=370662400.
Definition scan_steps:N:=4+155*limit.
Definition entries {F}(s:state 64 F)(p:word 64):N:=
 match Yj s p 88 with panSem.Word l=>
 match Yj s l 8 with panSem.Word n=>w2n n end end.
Lemma fits_parent {F}(s:state 64 F)p P:YG p ->Yiy s p P ->entries s p<=limit.
Proof.
intros(_ & Roof & _)(l & data & n & cap & Pub & Words & Floor & Pos & Head & Fit & Top & Sep).
change(w2n p+280<=2965299200)in Roof.
unfold entries;rewrite Pub;cbn iota;rewrite(proj1(proj2 Words));cbn iota;rewrite Qyy.Y1m by(unfold Qyy.wrap;lia);unfold limit;lia.
Qed.
Theorem advanced {F} C(start x t:state 64 F)parent hp(P:footprint)k:Ya8r<=C*16 ->
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached Yc0 start YUN x ->Yiy x parent P ->
evaluate(YUN,x)=(None,t) ->source_work YI YUN x=Some k ->
entries t parent=entries x parent+1.
Proof.
intro Rate;
intros M Fr Ev Hp Limit Band Pub At Owned Run W.
destruct(YaaR _ _ _ _ _ Run W)as(y & i & h & Go & Iw & Step & Hw & ->).
destruct(YBG _ _ _ _ _ Go Iw)as(vs & body & ls & rt & rv & z & j & Args & Look & Body & Work & -> & ->).
lazymatch type of Go with evaluate(panLang.Call _ ?f ?args,x)=_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;exact(conj Args(conj Look(Yaw0 _ _ _ _ _ Go))))end.
assert(Site:=reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_cast_no_check(eq_refl true)).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached Yc0 start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(YaxH start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor & H & Ord & Hi).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));repeat (rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence);reflexivity).

destruct(YcfF en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post & Keep).
destruct Owned as(l & data & count & cap & Public & Words & Floor & Head & Pos & Fit & Top & Sep).
destruct Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
destruct(Ybny en z parent entry l data cursor count cap rv Mx H Hi Floor Pos Fit Top
 ltac:(change(dimword 64)with 18446744073709551616;lia)
 ltac:(change(dimword 64)with 18446744073709551616;lia)Earg Lg Public Words Body)as(Header & _).
destruct(YIl _ _ _ _ Step)as(v & _ & ->).
change(entries z parent=entries x parent+1).
assert(PubZ:Yj z parent 88=panSem.Word l)by(unfold Yj;rewrite Keep by exact Pub;exact Public).
unfold entries;rewrite PubZ,Public;cbn iota;rewrite(proj1(proj2 Header)),(proj1(proj2 Words));cbn iota.
rewrite !Qyy.Y1m by(unfold Qyy.wrap;lia);reflexivity.
Qed.
Theorem scan_alive {F} C(start s:state 64 F)parent hp(P:footprint):Ya8r<=C*16 ->
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->
reached Yc0 start Yrt s ->Yiy s parent P ->has_heap s ->YhV C s Yrt scan_steps.
Proof.
intros Rate M0 Fr Ev Hp Lim Band Pub Site Own Hs.
set(inv:=fun(st:state 64 F)(m:N)=>reached Yc0 start Yrt st /\Yiy st parent P /\has_heap st /\ m=limit-entries st parent).
refine(YBy C s _ _ _(YhAg C inv YUN YbgX 151 _ _ _(limit-entries s parent)s _)_).
- intros st m z u j(At & Owned & Hst & ->)Test NZ Fuel Run J.
assert(Here:reached Yc0 start YUN(dec_clock st))by
exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Test NZ ltac:(lia))).
destruct(Ykqm C _ _ _ _ _ _ j Rate M0 Fr Ev Hp Lim Band Pub Here Owned Run J)as(NextOwn & Pay & Hu).
pose proof(advanced C _ _ _ _ _ _ j Rate M0 Fr Ev Hp Lim Band Pub Here Owned Run J)as Inc.
change(entries u parent=entries st parent+1)in Inc.
pose proof(fits_parent u _ _ Fr NextOwn)as Cap.
change(room(dec_clock st))with(room st)in Pay.
exists(limit-entries u parent);split;[lia|split;[|lia]].
exact(conj(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ Test NZ ltac:(lia)Run(or_introl eq_refl)))
 (conj NextOwn(conj Hu eq_refl))).
- intros st m r u(At & _)Run A;exact(row_alive_none(dec_clock st)u r(path_mapped _ _ _ _ M0 At)Run A).
- intros st m(_ & _ & Hst & _);exact Hst.
- exact(conj Site(conj Own(conj Hs eq_refl))).
- change(YI(While YbgX YUN))with 4;unfold scan_steps;lia.
Qed.
End LogFix.
Module LogSitesFix.
Import Base Classical lemmas finite_map string mlstring panLang Ast asm SourceAllocation extra alist.
Import list.
Import pan_commonProps words alignment QaOf Parameters SourceSemantics HostMemory.
Import QaN.
Import panSem QKg.
Import Qcp.
Import panProps.
Import QaUL Qacw Q6i QaHE QaPu QaP5.
Import QG.
Import QaGK Q9B Qab.
Import Q3t.
Import QZ Qa8Z.
Import QDA.
Import QD0 Qa82 Qgi Qgl.
Import QhM QkJ QAl QTe QN QJ QQ.
Import Qc6 Qa3y Qaf Qaa QdC Qau Qa81.
Import QcB QjQ QmW QzK Qcx Qm5 Qa1 QKE Qkr.
Import QbEq QcnZ Qcee Qcn0 QbL0 QbVn QxZ QceE Qh4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import LogFix.
Theorem YjFx C(u s:T):Ya8r<=C*16 ->
mapped u ->YeXi u ->reached Yc0 u(Seq Yrt Ywg)s ->has_heap s ->
YhV C s Yrt scan_steps.
Proof.
intros Rate Mp(parent & child & tab & hp & Ev & Kid & Own & Ptr & Lim & Fp & Fc & Below & T0 & T1)As Hs.
pose proof Fp as(_ & Up & _);change(w2n parent+280<=2965299200)in Up;assert(Dim:2965299200<dimword 64)by(apply N.ltb_lt;vm_cast_no_check(eq_refl true)).
pose proof(Yas1 u parent child Mp Ev Kid ltac:(lia)Fp s As)as Pre.
pose proof(YbxB u s parent _ Fp Pre Own)as Owns.

refine(scan_alive C _ _ parent hp(fun a=>a=(parent+n2w 88)%w)Rate Mp Fp Ev Ptr Lim _ eq_refl(reached_child _ _ _ _ _ _ As(seq_left_run _ _ _))_ Hs).
- intros a ->;right;rewrite Yq by lia;lia.
- exact(YdJ9 _ _ _ _(fun a Read=>or_introl Read)Owns).
Qed.
Theorem Ygll C:Ya8r<=C*16 ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YU s ->
forall en,reached YU s(Seq Yrt Ywg)en ->has_heap en ->YhV C en Yrt scan_steps).
Proof.
intro Rate;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ybg1)(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7))))).
intros input ctxt s0 k(D & Open & Facts & Meter & _)s At en Inside Hs.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock(k+2)s0)M Bs(YhK _(proj1 M)Sites))as(U & P).
set(start:=set_clock(k+2)s0)in *.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(YcH _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:YUu start(0+1))
by(intros q Late R;exact(YIE input ctxt s0(k+2)(0+1)D(YiU _ _ Setters)
(proj1(Yn2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YUu start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Ybdi input ctxt s0(k+2)1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(YbrC input ctxt s0(k+2)0 D Heads1 Made)as Facts0.
assert(Lv:YawC start).
{ intros head pre Hd Px On Late Op.
pose proof(YaH _ _ _ _(Qc6.Ycf head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:YayJ start).
{ intros head pre Hd Px On Late Dn;exact(YayI input ctxt s0(k+2)0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(YgYQ s en(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin & u & Fin & Vu & Ven).
pose proof(You 2 _ _ _ _(Yn _ _ _ _ _ _ At Fin))as LF.

pose proof(YfYu input ctxt s0(k+2)(YhN 2 fin)(YhN 2 u)D Heads1 Facts0 Clean0 U1 P1 Lv St LF(N.le_add_l _ _)
(You 2 _ _ _ _ Vu))as Ready.
exact(YjFx C u en Rate(path_mapped _ _ _ _(M:mapped(set_clock k s0)) (Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Fin Vu)))Ready Ven Hs).
Qed.
End LogSitesFix.

Module CleanupWalkFix.
Import string mlstring panLang ffi Submission QOT.
Import QTl lemmas asm Q9J Qaba Q4e panSem panProps.
Import extra.
Import Classical words Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qk8 pan_commonProps Ast GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Q3E Q3Y.
Import QIA QKe QnC QaaI Q47 Base Lia List.
Import Qsx Qyy QUx Qade.
Import SourceSemantics.
Import QaOf Parameters HostMemory.
Import QaUL.
Import Qacw Q6i QaHE QaPu QaP5 QaGK.
Import Qa8Z QDA QAl.
Import QTe Qa3y QaU QN.
Import QJ9.
Import QaH.
Import QJ Qa82 Qkr QKE QcnZ Qcee Qcn0 QbL0.
Import QceE QIB QxZ QDW Qi2 QwZ QuR.
Import QQ Qt9 Qh4 Qts Qnj Qa1 Qyk QDV Q1e QdUZ.
Import Qaxj QNZ QaHd QaEP.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations QdU0 LiveTable.
Definition log_mark(p:prog 64):option N:=match p with Seq(While _(Seq(panLang.Call _ f _)_))_=>if Yic f(strlit "log_append")then Some LogFix.scan_steps else None|_=>None end.
Definition YdE1 p:bool:=match log_mark p with Some _=>true|None=>false end.
Lemma YeG2:QaU.YeS YdE1 YU=[Seq Yrt Ywg].
Proof. vm_cast_no_check(eq_refl[Seq Yrt Ywg]). Qed.
Lemma Yjxp a b n:log_mark(Seq a b)=Some n ->n=LogFix.scan_steps.
Proof. cbn[log_mark];intro Q;repeat match type of Q with context[match ?x with _=>_ end]=>destruct x end;first[discriminate Q|injection Q as <-;reflexivity]. Qed.

Definition Ybdw:=List.app more_extras[List.last restore_given(strlit "state_restore",0);(strlit "htab_truncate",QcoA.Ybz7)].
Definition Yemm T X P:=YdvV lean_rate T X P log_mark 200 Yilh(QbVB.copy_row::QbVB.zero_row::Yemp::Yemq::low_base T X P).
Local Abbreviation YfLW:=(let T:=op_rows Ybdw in let X:=op_loops in let P:=few_paid(op_rows more_extras)X in mwalk lean_rate T X P(Yemm T X P)log_mark 200[]Ybv).
Definition YbFd:=Eval vm_compute in HeapPairing.value YfLW.
Lemma Yile:Yg1 YfLW YbFd=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg Qts.walk awalk lwalk mwalk Yko YdvV op_rows op_loops YkZ Ypt grow.
Lemma zero_hold {F} root(start:state 64 F):QDW.Yfp lean_rate root start QbVB.zero_row.
Proof.
intros ps body sh D s vs At M H L S R.
pose proof(QaQR.zero_bound F ps body sh D)as Q.
assert(B:Qh4.floor_ok body=true).
{ assert(J:option_map(fun d=>Qh4.floor_ok(fst(snd d)))(FLOOKUP Yi(strlit "memzero"))=Some true)
 by(vm_cast_no_check(eq_refl(Some true))).
 change(FLOOKUP Yi(strlit "memzero")=Some(ps,(body,sh)))in D.
 rewrite D in J;exact(f_equal (fun o=>match o with Some b=>b|None=>false end) J). }
refine(YW6 lean_rate _ _ _ B M H _).
intros r t k;exact(Q s r t k M).
Qed.
Section Alive.
Context {F:Type} (start:state 64 F).
Let root:=YU.
Hypothesis Cst:panSem.code start=Yi.
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Hypothesis Logs:forall en,reached root start(Seq Yrt Ywg)en ->has_heap en ->YhV lean_rate en Yrt LogFix.scan_steps.
Hypothesis Union:Yfp lean_rate root start Yemq.
Hypothesis Restore:Yfp lean_rate root start Yemp.
Lemma YgnI a b n(s:state 64 F):log_mark(Seq a b)=Some n ->reached root start(Seq a b)s ->mapped s ->has_heap s ->YhV lean_rate s a n.
Proof.
intros Q Re _ H.
assert(Sel:YdE1(Seq a b)=true)by(unfold YdE1;rewrite Q;reflexivity).
pose proof(QaU.Yc9 YdE1 root start s(Seq a b)Cst Re Sel)as In.
unfold root in In;rewrite YeG2 in In;destruct In as[Eq|[]].
rewrite(Yjxp _ _ _ Q);rewrite<-Eq in Re.
assert(Ea:Yrt=a)by exact(f_equal(fun p=>match p with Seq x _=>x|_=>p end)Eq).
rewrite<-Ea;exact(Logs s Re H).
Qed.
Lemma YfLU s:List.Forall(Ycg root start)Ybdw ->reached root start Ybv s ->mapped s ->has_heap s ->YhV lean_rate s Ybv YbFd.
Proof.
intros G Site M H;refine(YgqS _ _ _ _ _ log_mark root start(op_rows_hold root start Ybdw G) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot)_ YgnI 200%nat _ _ _ s(YhP _ _ Yile)Site M H(knows_none F s)).
unfold Yemm;apply YiOw;[exact(op_rows_hold root start Ybdw G)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact YgnI|].
constructor;[exact(StorageFix.copy_hold root start)|].
constructor;[exact(zero_hold root start)|].
constructor;[exact Restore|constructor;[exact Union|exact(low_base_hold root start Given Pre Hot Ybdw G)]].
Qed.
End Alive.
End CleanupWalkFix.

Module CleanupFix.
Import string mlstring panLang ffi Submission QTl.
Import lemmas asm Qaa9 Qaba Q0Z.
Import panSem panProps extra.
Import Classical words.
Import QVi.
Import Basic finite_map alist alignment option SourceAllocation list.
Import rich_list Qex.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics.
Import SubmissionModel.
Import QB9 QJv QLq QaaI Qael Q1d Q47.
Import Q4f Base Lia List.
Import Qyy QUx QxZ QDW QaH.
Import QN QT QJ QuR.
Import Qgl QQ Qt9 QiJ Qh4 Qts Qnj Qa1 Qac.
Import Q1e QcQG QdeM QdU0 QcoA QNZ QaHd QaEP Qbp Qade Qyk QWR QMZ QLp Qdu QnC Qaxj Q4e Qgi.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QbBJ LiveTable CleanupWalkFix.
Local Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition low_high_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(low_high T X P))split_all.
Definition low_high_flat_of:=match low_high_most with Some n=>n|None=>0 end.
Definition low_high_flat:=Eval vm_compute in low_high_flat_of.
Lemma low_high_checked:Yg1 low_high_most low_high_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_select R:=lwalk lean_rate(op_rows more_extras)op_loops[]R 200[]Ygf.
Definition low_select_flat_of:=match low_select[(dispatch_name,([top],low_high_flat))]with Some n=>n|None=>0 end.
Definition low_select_flat:=Eval vm_compute in low_select_flat_of.
Lemma low_select_checked:Yg1(low_select[(dispatch_name,([top],low_high_flat))])low_select_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition Ybp5:=Eval vm_compute in 31+YbFd.
Definition YcNn:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+YbFd)).
Lemma YcNn_eq:2+(1+N.max(low_select_flat+5)(28+YbFd))=YcNn.
Proof. vm_cast_no_check(eq_refl YcNn). Qed.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yeg low_opcodes op_rows op_loops few_paid low_high low_select_flat YbFd YcNn.
Section SelectAlive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Lemma low_dispatch_alive:Yfp lean_rate root start(dispatch_name,([top],low_high_flat)).
Proof.
intros ps body sh D s vs Site M H _ _ _.
cbn[fst]in D;rewrite Yaac in D;injection D as _ <- _.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ _ _ _ a(YhP _ _ low_high_checked)Ia)as(j & Q & Le).
exact(YBy _ _ _ _ _(YJW _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (low_high_hold root start Given Pre Hot)200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Lemma low_select_alive s:reached root start Ygf s ->mapped s ->has_heap s ->YhV lean_rate s Ygf low_select_flat.
Proof.
intros Site M H;assert(D:List.Forall(Yfp lean_rate root start) [(dispatch_name,([top],low_high_flat))])by(constructor;[exact low_dispatch_alive|constructor]).
refine(YJW _ _ _[]_ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (List.Forall_nil _)D 200%nat _ _ _ s(YhP _ _ low_select_checked)Site M H(knows_none F s)).
Qed.
End SelectAlive.
Lemma YgKT:QbVn.Ya8r<=lean_rate*16.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma YfLV {F} (s:state 64 F):List.Forall(Ycg YU s)more_extras ->
Ycg YU s(List.last restore_given(strlit "state_restore",0)) ->
Ycj YU s(Yh guestFn_htab_truncate)QcoA.Ybz7 ->List.Forall(Ycg YU s)Ybdw.
Proof.
intros Gm Un Ct;unfold Ybdw;apply List.Forall_app;split;[exact Gm|constructor;[exact Un|constructor;[|constructor]]].
refine(YhB _ _ "htab_truncate" _ _ _ Ct);match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end.
Qed.
Lemma YhlE {F} (s:state 64 F):(forall x,reached YU s(Yh guestFn_htab_union_into)x ->mapped x ->has_heap x ->YhV lean_rate x(Yh guestFn_htab_union_into)QcAl.Yb5P) ->
QDW.Yfp lean_rate YU s Yemq.
Proof.
intros U ps body sh D x vs Re M H _ _ _;change(FLOOKUP Yi(strlit "htab_union_into")=Some(ps,(body,sh)))in D;rewrite YLN in D.
assert(E:body=Yh guestFn_htab_union_into)by congruence.
subst body;exact(U x Re M H).
Qed.
Lemma Yhlw {F} (s:state 64 F):QbBI.YbwI YU s ->QDW.Yfp lean_rate YU s Yemp.
Proof.
intros Q ps body sh D x vs Re M H _ _ _.
assert(E:body=Yh guestFn_state_restore).
{ assert(K:match FLOOKUP Yi(strlit "state_restore")with Some(_,(b,_))=>b|None=>panLang.Skip end=Yh guestFn_state_restore)by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
change(FLOOKUP Yi(strlit "state_restore")=Some(ps,(body,sh)))in D;rewrite D in K;exact K. }
subst body;intros r t k E N W A.
exact(Q x r t k Re M E N W H A lean_rate ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))).
Qed.
Section Premises.
Hypothesis Sm:YyE YU(Yh guestFn_destroy_storage)Yqd.
Hypothesis Given:Ys9 Yi8.
Theorem Ydqx:Q4f.cleanup_bound lean_rate Ybp5.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _(YaI _ _ Given YfLT)Qbhk.done_pairs_hold) (YaI _ _ Sm(Qdfl.YgA0 lean_rate ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))))) (YaI _ _ YJe(YaI _ _(YaI _ _(LogSitesFix.Ygll lean_rate YgKT)Qdfo.undo_inside_rounds)undo_inside_rounds)))).
intros input ctxt s0 k((((G & Ct) & Pair) & Site & Union) & E & (Logs & Quick) & Undo)s t j At Run M H(mid & u & n & L & _ & Eq & Exit & W & End & Fee).
specialize(G s At);pose proof(more_from s G(Site s At))as Gm.
assert(G4:List.Forall(Ycg YU s)Ybdw).
{ refine(YfLV s Gm _(Ct s At)).
refine(YhB _ _ "state_restore" _ _ _(Undo s At));match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. }
assert(Hm:has_heap mid)by(change(has_heap(Yl mid));rewrite Eq;exact H).
pose proof(proj1(YfLU s(proj1 M:panSem.code s=Yi)Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _ G(Pair s t At Run))) (hot_inside _ _ _ At E) (Logs s At) (YhlE s(Union s At)) (Yhlw s(Quick s At))mid G4(reached_child _ _ _ _ _ _(select_edge s) (seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hm None u n Exit ltac:(discriminate)W eq_refl))as Bound.
change(room mid)with(room(Yl mid))in Bound;rewrite Eq in Bound;change(room(Yl s))with(room s)in Bound.
change(room t)with(room(Yl t));rewrite End;change(room(Yl u))with(room u).
change Ybp5 with(31+YbFd);lia.
Qed.
Theorem Yilf:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
 evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga lean_rate s YU YcNn).
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _(YaI _ _ Given YfLT)Qbhk.done_pairs_hold) (YaI _ _ Sm(Qdfl.YgA0 lean_rate ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))))) (YaI _ _ YJe(YaI _ _(YaI _ _(LogSitesFix.Ygll lean_rate YgKT)Qdfo.undo_inside_rounds)undo_inside_rounds)))).
intros input ctxt s0 k((((G & Ct) & Pair) & Site & Union) & E & (Logs & Quick) & Undo)s t At Run M H.
specialize(G s At);pose proof(more_from s G(Site s At))as Gm.
pose proof(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _ G(Pair s t At Run)))as Pre;pose proof(hot_inside _ _ _ At E)as Hot.
assert(G4:List.Forall(Ycg YU s)Ybdw).
{ refine(YfLV s Gm _(Ct s At)).
refine(YhB _ _ "state_restore" _ _ _(Undo s At));match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. }
assert(Parts:exists u v,evaluate(Ygf,Ya2 s)=(None,u) /\evaluate(Ybv,u)=(None,v)).
{ change(evaluate(Dec(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;change(eval s(panLang.Const(n2w 0)))with(Some(ValWord(n2w 0):panSem.v 64))in Run;cbv beta iota in Run.
destruct(bool_decide _)in Run;[|discriminate Run].
match type of Run with context[evaluate(_,?en)]=>change en with(Ya2 s)in Run end.
destruct(evaluate(Seq Ygf Ybv,Ya2 s))as[o z]eqn:B;injection Run as -> _.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(Ygf,Ya2 s))as[[o|]u]eqn:L;[discriminate B|exists u,z;split;[reflexivity|exact B]]. }
destruct Parts as(u0 & v0 & L0 & X0).
rewrite <-YcNn_eq.
refine(QLp.dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+N.max(low_select_flat+5)(28+YbFd))eq_refl _).
refine(QMZ.Yaq8 _ s low_select_flat YbFd _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(Ygz5 _ _ _ _ _ L0(low_select_alive YU s Gm Pre Hot(Ya2 s) (reached_child _ _ _ _ _ _(select_edge s) (seq_left_run _ _ _))M H)).
- intros u L Hu;rewrite L0 in L;injection L as <-.
exact(Ygz5 _ _ _ _ _ X0(YfLU s(proj1 M:panSem.code s=Yi)Gm Pre Hot(Logs s At) (YhlE s(Union s At)) (Yhlw s(Quick s At))u0 G4(reached_child _ _ _ _ _ _(select_edge s) (seq_right_run _ _ _ _ L0)) (YP _ _ _ _ L0(M:mapped(Ya2 s)))Hu)).
Qed.
End Premises.
End CleanupFix.

Module ExitFix.
Import words lemmas asm Base.
Import Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations Ast.
Import GasLimit HostMemory Submission QN QT QQ.
Import Qdn Qgl.
Import QJ9 QJ QOT QnC QQJ QuR Qt9 Qyk Qnj.
Import Qa1 Qb6 QTl Qts QwZ QB9 Qh4 Qws Qdu QLp.
Import Qqg QMZ Q9J Q87 QWR QN7 Q0Z QJv Qaa8 QaaW QKF Qaa9 Qaba QNZ.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Import ListNotations.
Definition lean_rate:=ScanFix.lean_builder_rate.
Definition witness_rate:=Qco2.witness_rate.
Definition Yh9:=HeapWS.ws_layers.
Definition YJe:=HeapWS.ws_environment.
(* A non-returning dispatch cannot use the normal-round slab premises. *)
Definition read_row:YeT:=(strlit "ws_get_storage",([top;top],ReadFix.read_fee)).
Definition hot_plan:=List.app Q74.tab_names
 (List.filter(fun a=>negb(Qi2.Yic(fst a)(strlit "ws_get_storage")))Q74.late_names).
Definition split_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200
 (List.app hot_plan(List.app YasK Y5b))[read_row;LiveTable.ws_row;LiveTable.decode_row].
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)R ->
YID lean_rate m R split_all=Some n ->
Ych lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ(YYi lean_rate m R)split_all n a C Ia)as(j & Q & Le).
unfold YYi in Q.
destruct(walk_ok lean_rate _ Yii R root start A
(Yot root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Local Abbreviation dispatch_quote:=(let m:=Yeg LiveTable.more_extras in YID lean_rate m(split_rows m)split_all).
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Lemma read_hold {F} root(start:state 64 F):
 Ycg root start Qws.Y25 ->Yfq witness_rate root start(QnC.Ydb Yh9) ->
 Yfc lean_rate root start read_row.
Proof.
intros D E ps body sh L s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "ws_get_storage")=Some(ps,(body,sh)))in L.
pose proof(HeapRead.code_paid root start ReadFix.floor_rate _ _ _ QcSs.read_code
 (ReadFix.read_paid root start D E) _ _ _ L)as P.
pose proof QcSs.read_code as Q;unfold Q6l.Y2V in Q;rewrite L in Q;injection Q as Eq;subst body.
refine(Q5l.YPG ReadFix.floor_rate lean_rate s Qws.YaxI _ _ _ M H(P s Site M H));
[apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
Qed.
Theorem marked_dispatch {F} root(start:state 64 F):
List.Forall(Ycg root start)LiveTable.more_extras ->Ycg root start Qws.Y25 ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Ych lean_rate root start(Yh guestFn_op_dispatch)mark_flat.
Proof.
intros G D E.
refine(split_cost root start _ _ _(YmZ _ _ _ G)_ mark_checked).
unfold split_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|].
constructor;[exact(read_hold _ _ D E)|constructor;[exact(LiveTable.ws_holds _ _ G)|]].
constructor;[exact(LiveTable.decode_holds _ _ E)|constructor].
Qed.
Definition exit_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 YacJ[].
Local Abbreviation exit_cost m:=(walk lean_rate(known m sharp_rows)Yii(exit_rows m)200[]Ybv).
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yeg lower_given)with Some n=>n|None=>0 end.
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))| |- _=true=>vm_cast_no_check(eq_refl true) end. Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaZ(Yeg Yrg)) [(dispatch_name,mark_flat)]Ygf=Some mark_select.
Proof. match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))| |- _=true=>vm_cast_no_check(eq_refl true) end. Qed.
Definition terminal:=Eval vm_compute in N.max(mark_select+5)(28+revert_exit_flat).
Definition revert_exit:=2+(1+terminal).
Theorem revert_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->YGj lean_rate YU revert_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Given(YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k((G & Site & Union) & E & Logs & Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))| |- _=true=>vm_cast_no_check(eq_refl true) end|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(Dec:Ycg YU s Qws.Y25).
{ exact(List.Forall_inv(List.Forall_inv_tail(List.Forall_inv_tail(List.Forall_inv_tail(List.Forall_inv_tail(List.Forall_inv_tail G)))))). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,mark_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ (LiveTable.more_from s G(Site s At)) Dec B). }
pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))| |- _=true=>vm_cast_no_check(eq_refl true) end. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))| |- _=true=>vm_cast_no_check(eq_refl true) end. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v))| |- _=true=>vm_cast_no_check(eq_refl true) end. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+terminal)eq_refl _).
refine(Yaq8 _ s mark_select revert_exit_flat _(proj1 M)M H _ _ _ _).
- apply N.leb_le;vm_cast_no_check(eq_refl true).
- apply N.leb_le;vm_cast_no_check(eq_refl true).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
Definition clean:=CleanupFix.Ybp5.
Definition cleanup:=CleanupFix.Ydqx.
End ExitFix.

Module ArmFix.
Import string mlstring panLang ffi Submission lemmas asm Q9J panSem.
Import panProps extra Classical words.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel Qbp.
Import QKE QaaI Base Lia List.
Import QUx Q1e QNZ ListNotations LiveTable.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
End ArmFix.

Module SelfArmFix.
Import string mlstring panLang ffi Submission QJ9.
Import lemmas asm Q9J panSem panProps.
Import extra.
Import Classical words.
Import QIB.
Import Basic finite_map alist alignment option SourceAllocation.
Import list rich_list Qex.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qca.
Import QKE QaaI Base.
Import Lia List Qyy QUx.
Import QxZ Qade Qaa Qay QaH.
Import Qbp QiU Qor QN QT QJ Qi2.
Import QwZ QPT QuR QAI QG9 QQ Qt9 QiJ Qh4 Qts.
Import Qnj QaK Qa1 Qdi Qac Qyk Q1e Qbfr QDW QbkI QNZ Qbfq.
Import ListNotations Qb02 Qa1A QbFb QbMr QbIA QbMl QbQZ QbMm QdfI Qcr LiveTable.
Import ReadRowsFix SlabFix SubFix ArmFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
Local Abbreviation top:=(0,2^64-1).
Definition selfb:=Yh guestFn_op_selfbalance.
Definition YeUt:YeT:=(strlit "stack_push",([top],Qa0I.push_fee)).
Definition YdV3 T X P:=Yko lean_rate T X P 200 call_plan(YeUt::(gao,([top],slab_account_fee))::read_rows T X P).
Definition Yc8G:N:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in plain_fee(YdV3 T X P) (strlit "op_selfbalance")).
Definition YdV2:YeT:=(strlit "op_selfbalance",([],Yc8G)).
Lemma Yk51:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in has_row(YdV3 T X P) (strlit "op_selfbalance")Yc8G)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition Ye50:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in low_arm T X P[YdV2] (71,71).
Definition Yc8E:N:=Eval vm_compute in match Ye50 with Some n=>n|None=>0 end.
Lemma Yk5R:Yg1 Ye50 Yc8E=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ykk2:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_stack_push,One)).
Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Lemma Ykla:floor_ok(Yh guestFn_stack_push:prog 64)=true. Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Lemma Yk5T:FLOOKUP Yi(strlit "op_selfbalance")=Some([],(selfb,One)). Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Lemma Yk5S:bodyof(strlit "op_selfbalance")=selfb. Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Local Opaque fixed fixed_rows sharp_rows known Yeg walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid slab_account_fee read_rows Yc8G Yc8E Qa0I.push_fee.
Lemma Yklo {F} (root:prog 64) (start:state 64 F):Ycg root start(YaYs,Qa0I.push_fee) ->Yfp lean_rate root start YeUt.
Proof.
intros G ps body sh D s vs At M H Lo Sh Rg;unfold YeUt in D |- *;cbn[fst snd]in D |- *.
pose proof(G ps body sh D)as Gb;cbn[fst snd]in Gb.
pose proof Ykk2 as K;rewrite D in K.
pose proof(f_equal(fun o=>match o with Some(_,(b0,_))=>b0|None=>body end)K:body=Yh guestFn_stack_push)as ->;clear K D.
refine(Ybnp lean_rate s _ _(YMS lean_rate s _ _ Ykla M H _)).
intros r t k E Nt W;exact(Gb s r t k At M E Nt W).
Qed.
Lemma Yk50 {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Ycg root start(YaYs,Qa0I.push_fee) ->
(forall z,reached root start selfb z ->slab_reads selfb z) ->Yfp lean_rate root start YdV2.
Proof.
intros W G Rd ps body sh D s vs At M H Lo Sh Rg;unfold YdV2 in D,Rg |- *;cbn[fst snd]in D,Rg |- *.
pose proof Yk5T as K;rewrite D in K.
pose proof(f_equal(fun o=>match o with Some(_,(b0,_))=>b0|None=>body end)K:body=selfb)as ->;clear K.
pose proof(walk_facts_at root start selfb s W At)as(Given & Pre & Hot).
assert(All:List.Forall(Yfp lean_rate selfb s) (YdV3(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops))).
{ unfold YdV3;apply YCb;[exact(op_rows_hold selfb s more_extras Given)|apply op_loops_hold|exact(few_paid_hold selfb s Given Pre Hot)|].
constructor;[exact(Yklo selfb s(YbZV root start selfb s _ At G))|].
constructor;[exact(slab_account_row selfb s Given Pre Hot(Rd s At))|exact(read_rows_hold selfb s Given Pre Hot)]. }
exact(proj1(List.Forall_forall _ _)All(strlit "op_selfbalance",([],Yc8G)) (has_row_in _ _ _ Yk51)ps selfb sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Definition YbPz:N:=Eval vm_compute in 139+Yc8E.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Facts:walk_facts root start.
Hypothesis Slab:forall z,reached root start selfb z ->slab_reads selfb z.
Theorem Yk5Z s t k:reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->~deep t ->
YbM s t k \/exists b j,YAM s t b j /\k<=139+j /\(w2n b=71 ->k+lean_rate*room t<=YbPz+lean_rate*room s).
Proof.
intros At M Heap Run W Nd.
destruct(classic(YbM s t k))as[Clean|NC];[left;exact Clean|].
destruct(Ynt s t k(proj1 M)Run W)as[Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=Ybj(Ya2 s)pc)in *;set(entry:=YaY at_call(w2w b))in *.
destruct(YgY at_call u _ j' (proj1 M)Byte Go J')as(z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YP _ _ _ _ E(M:mapped entry)).
pose proof(YZv YI 3 _ _ YajH(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(Yip _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YavJ Mz Hz Handler eq_refl)). }
destruct Cost as(Cost & r & E & Nt & Rs & Low).
right;exists b,j;split;[exists pc;auto|split;[exact Cost|intro B71]].
assert(Ha:insideb(w2n b,w2n b) (w2n b)=true)by(unfold insideb;cbn[fst snd];rewrite N.leb_refl;reflexivity).
set(a:=(w2n b,w2n b))in *.
pose proof(YlC root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yis root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YfA y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as <-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Yawk a _ Ha). }
assert(Push:Ycg dispatcher entry(YaYs,Qa0I.push_fee)).
{ refine(YgYT s t k pc b M Run W NC Nd Pc Byte _);rewrite B71;unfold YaPL;cbn[List.In];lia. }
pose proof(walk_facts_at root start dispatcher entry Facts There)as Fe;pose proof Fe as(Given & Pre & Hot).
assert(Row:List.Forall(Yfp lean_rate dispatcher entry) [YdV2]).
{ constructor;[|constructor];refine(Yk50 dispatcher entry Fe Push _);intros z0 Az;exact(Slab z0(Yn _ _ _ _ _ _ There Az)). }
pose proof(YhP _ _ Yk5R)as Arm;unfold Ye50 in Arm;cbv zeta in Arm.
unfold a in Kn;rewrite B71 in Kn.
destruct(YJW _ _ _ _ _ dispatcher entry(op_rows_hold dispatcher entry more_extras Given) (op_loops_hold dispatcher entry) (few_paid_hold dispatcher entry Given Pre Hot)Row 200%nat _ _ _ entry Arm(reached_root _ _) (M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change YbPz with(139+Yc8E);lia.
Qed.
End Round.
End SelfArmFix.

Module SelfRoundFix.
Import QczZ string mlstring panLang ffi Submission.
Import QTl lemmas asm Qaa8 Q0Z.
Import panSem panProps extra.
Import Classical words.
Import QVi.
Import Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qex.
Import Qk8 pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics.
Import SubmissionModel QG Qca Q3E.
Import Qyh Q3Y QB9.
Import QIA QKe QJv QLq QaaI Qael Q1d.
Import Base Lia List.
Import Qyy QUx QE5 Qay QaH.
Import QN QT QJ QPT Qgi.
Import Qgl QQ Qt9 QiJ Qh4 Qts Qnj Qa1 Qdi.
Import Qyk Q3g QDV Q1e QNZ Qa6g ListNotations Qa1A QceK QbIA.
Import QcoF QcAx QC8 Qarj QdfJ LiveTable SelfArmFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work Qts.walk Q1e.lwalk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Premises.
Hypothesis Sm:YyE YU(Yh guestFn_destroy_storage)Yqd.
Hypothesis Given:Ys9 Yi8.
Definition self_shallow root(start:S)rate fee:Prop:=forall s t k,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->~deep t ->room t<=room s /\
(k+rate*room t<=fee+rate*room s \/(exists b j,w2n b<>71 /\~YbM s t k /\YAM s t b j /\k<=139+j) \/YbM s t k).
Theorem Yg3P:covered_starts(fun _ _ s0 k=>self_shallow QG.entry_call(set_clock k s0)lean_rate YbPz).
Proof.
refine(YaAr 3 _ _(Yb9 _ _ _(YaI _ _ rounds_slab(YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe)))_).
{ intros input ctxt s0 k(Slab & ((G & Pair) & Site & _) & E)Late.
refine((fun H=>H) (_:forall s t j,reached QG.entry_call(set_clock k s0)YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some j ->~deep t ->
YbM s t j \/exists b i,YAM s t b i /\j<=139+i /\(w2n b=71 ->j+lean_rate*room t<=YbPz+lean_rate*room s))).
intros s t j At M H Run W Nd.
refine(Yk5Z YU s _ _ s t j(reached_root _ _)M H Run W Nd).
- exact(conj(more_from s(G s At) (Site s At)) (conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))).
- intros z Az;pose proof(Slab Late s At(strlit "op_selfbalance",71)ltac:(unfold YVB;cbn[List.In];tauto)z)as Q;cbn[fst]in Q;rewrite Yk5S in Q;exact(Q Az). }
intros input ctxt s0 k Cm All s t j At M H Run W Nd.
destruct(Yip _ s t None YamV M H Run eq_refl)as[Down _];split;[exact Down|].
destruct(classic(YbM s t j))as[Cl|NC];[right;right;exact Cl|].
destruct(one_byte _ _ s t j At M H Run W)as[Cl|(b & i & Op & Le)];[contradiction|].
destruct(N.eq_dec(w2n b)71)as[B|B];[left|right;left;exists b,i;auto].
pose proof(Ybcj _ _ _ _ Cm At)as Cs.
destruct(All(raised 3 s)(raised 3 t)j(YWp 3 _ _ _ _ At)M H(YYp 3 _ _ _ _ Run ltac:(discriminate))ltac:(rewrite(YaYz _ 3 _ _ Cs);exact W)Nd)as[Cl|(b2 & i2 & (pc2 & P2 & F2 & _) & _ & Fee)].
- destruct(NC(YjAw 3 s t j Cs Cl)).
- destruct Op as(pc & Pc & Fetch & _).
rewrite YbwP in P2.
change(Ybj(Ya2(raised 3 s))pc2)with(raised 3(Ybj(Ya2 s)pc2))in F2;rewrite YbwP in F2.
pose proof(Yj3 s pc pc2 b b2 Pc P2 Fetch F2)as Eq.
exact(Fee(eq_trans(eq_sym Eq)B)).
Qed.
End Premises.
End SelfRoundFix.

Module SetsFix.
Import string mlstring panLang ffi Submission QJ9 QOT.
Import QTl lemmas asm Q9J Q4e.
Import panSem panProps extra.
Import Classical.
Import words.
Import Qts QIB Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel Qaa QaH.
Import QJ QuR.
Import Qyk Qws QKE QnC QaaI.
Import Base QN QT Qnj QwZ Lia.
Import List Qyy QUx.
Import Qade QDW Q1e QNZ QaHd.
Import QaEP ListNotations Qaxj Qaln QaRy LiveTable.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition set_table T X P:=Yko lean_rate T X P 200 set_plan(set_only_row::low_high T X P).
Definition fee_or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition set_fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in
(fee_or_zero(Qts.Ydb R(strlit "get_code") [top;top]),fee_or_zero(Qts.Ydb R(strlit "warm_address") [top]),
(fee_or_zero(Qts.Ydb(low_high T X P) (strlit "get_code") [top;top]),fee_or_zero(Qts.Ydb(low_high T X P) (strlit "warm_address") [top])))).
Definition set_rows:list YeT:=Eval vm_compute in[(strlit "get_code",([top;top],fst(fst set_fees)));(strlit "warm_address",([top],snd(fst set_fees)))].
Lemma set_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in List.forallb(row_in R)set_rows)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid YIQ.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma set_table_hold:(forall u,reached root start (Yh guestFn_htab_set) u ->Qao5.set_ok u) ->List.Forall(Yfp lean_rate root start) (set_table T op_loops P).
Proof.
intro Ok;unfold set_table;apply YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(SetFix.set_row_holds root start Ok)|exact(low_high_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->QarC.Ytg root start ->List.Forall(Yfp lean_rate root start)set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(row_in_in _ _(proj1(List.forallb_forall _ _)set_checked a Ia))as Ra;cbv zeta beta in Ra.
intros ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code \/body=Yh guestFn_warm_address).
{ destruct Ia as[<-|[<-|[]]];cbn[fst]in D.
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "get_code")=Some(ps0,(Yh guestFn_get_code,sh0)))by(apply LiveTable.body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct Dg as(ps0 & sh0 & Dg);left;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p |None=>body end) (eq_trans(eq_sym D)Dg)).
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "warm_address")=Some(ps0,(Yh guestFn_warm_address,sh0)))by(apply LiveTable.body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct Dg as(ps0 & sh0 & Dg);right;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p |None=>body end) (eq_trans(eq_sym D)Dg)). }
refine(proj1(List.Forall_forall _ _)(set_table_hold body s _ _ _(fun u Ru=>Rd body s u Eb At Ru))a Ra ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(Yn _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YoE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
End SetsFix.

Module CodeFix.
Import Qas3 Parameters.
Import Qar Qaq QaO string mlstring panLang ffi Submission.
Import QtE QJ9 QOT QTl lemmas asm.
Import Q9J Q4e panSem panProps.
Import extra.
Import Classical words.
Import Qts QIB.
Import QAD Basic finite_map.
Import alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE.
Import Observations SourceSemantics SubmissionModel QG QaH.
Import QuR Qh4.
Import Qyk QKE QnC QaaI Base Qay QN QT.
Import QQ QwZ Lia List Qi2.
Import Qyy QUx.
Import Qade Qaqe QNZ QaHd QaEP Qaxj Qaln QaRy Qazz QaGo.
Import ListNotations Qbi3 QxZ QDW Q1e QJ Qnj Qqg QaG QaA Qgr Qao5.
Import QbMn LiveTable SetFix ReadRowsFix SlabFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition part_walk p:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in lwalk lean_rate T X P(set_only_row::low_high T X P)200[]p.
Definition eq_walk:option N:=option_map fst(TableFix.literal(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee &&(same_as(part_walk code_if1)if1_fee &&(same_as(part_walk code_if2)if2_fee &&(same_as(part_walk code_if3)if3_fee &&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YI getc+(eq_fee+((1+(if1_fee+
(YI(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(Qa1x.get_60+
(1+(if2_fee+(1+((YI block_get+(Qa1x.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition code_row:YeT:=(strlit "get_code",([top;top],code_fee)).
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->
QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YhV lean_rate(set_locals ls(dec_clock u))b Qa1x.get_60.
Proof.
intros M H(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ru)Kk En.
pose proof Ru as(hp & old & fresh & warm & _ & _ & _ & _ & _ & Fm & Mf & _ & Bs & Ts & _).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o & Row & Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> & tab & T & Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)
by exact(FirstDirectRows.Yhy u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(unfold YR,QbC.Yag;right;split;reflexivity).
assert(In0:YA fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(QbhT.YbkJ en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence
Rn Row Cell Own In0 M T)as(hp' & r & Rd & _).
exact(Qa1x.Ybw9 lean_rate en hp' r Rd H).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid YIQ.
Theorem code_row_alive {F}(root:prog 64)(start:state 64 F):List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
(forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Yfp lean_rate root start code_row.
Proof.
intros Given Pre Hot Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in *.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite D0 in D;injection D as <- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start more_extras Given)as Ts.
assert(Rs:List.Forall(Yfp lean_rate root start)(set_only_row::low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)))
by(constructor;[exact(set_row_holds root start Sets)|exact(low_high_hold root start Given Pre Hot)]).
pose proof parts_checked as K;apply andb_true_iff in K as(K0 & K);apply andb_true_iff in K as(K1 & K);apply andb_true_iff in K as(K2 & K);apply andb_true_iff in K as(K3 & K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YhV lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(YJW lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(few_paid_hold root start Given Pre Hot)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YBy _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with |-YhV _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1 & v1 & S1) & (e2 & v2 & S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Yic _ _)in Q;[injection Q as <-;apply top_ranged|]);discriminate Q. }
apply(YaiD lean_rate 0);[exact M|exact H| |match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1 & V & L & _);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(TableFix.literal(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite <-Ka.
assert(Tq2:TableFix.literal(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))
by(rewrite <-Tq;f_equal;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
exact(proj1(Yabj root start TableFix.literal(TableFix.literal_ok root start)(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2
(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1 & Q2 & Q3 & Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YAA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(Qa1x.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Y7f;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1 & P2 & P3 & P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YAA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(Qa1x.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YAA.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YP _ _ _ _ Eu M2)as Mu.
apply YAA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YP _ _ _ _ Ew Mu)Hw).
Qed.
End CodeFix.

Module SlabRowsFix.
Import Qas3 Parameters.
Import string mlstring panLang ffi Submission.
Import QJ9 QOT QTl lemmas asm.
Import Q9J Q4e panSem panProps extra.
Import Classical.
Import words.
Import Qts QIB Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge.
Import NatE Observations SourceSemantics SubmissionModel Qaa QaH QJ.
Import QuR.
Import Qyk Qws QKE QnC QaaI Base QN.
Import Qnj QwZ Lia List Qi2.
Import Qyy QUx.
Import Qade Qath QDW Q1e QNZ QaHd QaEP Qaxj Qxt Qcr QaRy Qazz.
Import QaGo ListNotations QbIC Qyk LiveTable ReadRowsFix SlabFix SetsFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition slab_table T X P:=Yko lean_rate T X P 200((strlit "stack_push",[top])::(strlit "stack_push_word",Qyk.tops "stack_push_word")::call_plan)(QbIC.copy_row::QbIC.zero_row::(gao,([top],slab_account_fee))::read_rows T X P).
Definition slab_set_table T X P:=Yko lean_rate T X P 200((strlit "stack_push",[top])::(strlit "stack_push_word",Qyk.tops "stack_push_word")::call_plan)(QbIC.copy_row::QbIC.zero_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition slab_rows:list YeT:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in
List.map(fun f=>(f,([],plain_fee(if List.existsb(Yic f)set_ops then Q else R)f)))op_names).
Lemma slab_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in
List.forallb(fun a:YeT=>List.existsb(Yic(fst a))op_names &&(match fst(snd a)with[]=>true|_=>false end &&
has_row(if List.existsb(Yic(fst a))set_ops then Q else R) (fst a) (snd(snd a))))slab_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid set_rows YHt ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma slab_table_hold:slab_reads root start ->List.Forall(Yfp lean_rate root start) (slab_table T op_loops P).
Proof.
intro Rd;unfold slab_table;apply YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
pose proof(ChildFix.memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
Lemma slab_set_table_hold:slab_reads root start ->QarC.Ytg root start ->List.Forall(Yfp lean_rate root start) (slab_set_table T op_loops P).
Proof.
intros Rd St;unfold slab_set_table;apply YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
pose proof(ChildFix.memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem slab_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
(forall f,List.In f op_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) ->
(forall f,List.In f set_ops ->forall z,reached root start(bodyof f)z ->QarC.Ytg(bodyof f)z) ->List.Forall(Yfp lean_rate root start)slab_rows.
Proof.
intros Given Pre Hot Rd St;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)slab_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in *;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g & Ig & Eg);destruct(YfA f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in *.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At |- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(Ycg body s)more_extras)
by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(Yn _ _ _ _ _ _ At Ax))).
assert(P2:Yfc lean_rate body s(Ykb few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
assert(H2:Yfq witness_rate body s(QnC.Ydb Yh9))
by(intros f0 ps' b rt n0 D' Q;exact(YoE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
destruct(List.existsb(Yic f)set_ops)eqn:K.
- assert(Ss:QarC.Ytg body s).
{ apply List.existsb_exists in K as(g & Ik & Ek);destruct(YfA f g)as[<-|];[|discriminate Ek].
rewrite Eb in At |- *;exact(St f Ik s At). }
exact(proj1(List.Forall_forall _ _)(slab_set_table_hold body s G2 P2 H2 Rs Ss)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- exact(proj1(List.Forall_forall _ _)(slab_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
End SlabRowsFix.

Module OpenRowsFix.
Import Qas3 Parameters.
Import Qar string mlstring panLang ffi Submission.
Import QJ9 QOT QSz QTl lemmas asm.
Import Q9J Q4e panSem panProps.
Import extra.
Import Classical words.
Import Qts QIB.
Import Basic finite_map alist alignment option.
Import SourceAllocation list rich_list.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qaa QaH QJ.
Import QuR Qyk.
Import Qws QKE QnC QaaI Base QN QT.
Import Qnj QwZ Lia List Qi2.
Import Qyy QUx.
Import Qade Qath QDW Q1e QNZ QaHd QaEP Qaxj Qxt Qcr QaRy.
Import Qazz QaGo ListNotations Qbi3 Qbmz QbMn QbIC LiveTable ReadRowsFix SlabFix SetsFix.
Import CodeFix SlabRowsFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition read_set_table T X P:=CopyLive.Yko lean_rate T X P 200(List.app QbVC.Yesz ((strlit "msg_new_scratch",[])::(strlit "child_message",Qyk.tops "child_message")::(strlit "stack_push",[top])::(strlit "stack_push_word",Qyk.tops "stack_push_word")::read_set_plan)) (ChildFix.literal_zero::SignerFix.htab_set_row::Qbs5.scan_row::copy_row::zero_row::code_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition read_set_rows:list YeT:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_set_table T X P in
List.map(fun f=>(f,([],plain_fee R f)))table_names).
Local Opaque CopyLive.Yko CopyLive.lwalk.
Lemma read_set_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_set_table T X P in
List.forallb(fun a:YeT=>List.existsb(Yic(fst a))table_names &&(match fst(snd a)with[]=>true|_=>false end &&
has_row R(fst a) (snd(snd a))))read_set_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma code_row_sites {F}(root:prog 64)(start:state 64 F):List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->QarC.Ytg root start ->
(forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->Yfp lean_rate root start code_row.
Proof.
intros Given Pre Hot St Here ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code).
{ assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
cbn[fst code_row]in D;rewrite D0 in D;injection D as _ <- _;reflexivity. }
refine(code_row_alive body s _ _ _ _ _ ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(Yn _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YoE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
- rewrite Eb in At |- *;intros u Au;exact(St _ s u(or_introl eq_refl)At Au).
- intros e Ae;exact(Here e(Yn _ _ _ _ _ _ At Ae)).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yeg walk awalk lwalk Yko op_rows op_loops YkZ Ypt grow low_base low_mid low_high few_paid set_rows YHt ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_set_table_hold:Yfp lean_rate root start Qbs5.scan_row ->slab_reads root start ->QarC.Ytg root start ->
(forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->List.Forall(Yfp lean_rate root start) (read_set_table T op_loops P).
Proof.
intros Scan Rd St Hcode;unfold read_set_table;apply CopyLive.YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[apply ChildFix.literal_zero_ok|].
constructor;[exact(ChildFix.set_paid root start)|].
constructor;[exact Scan|].
pose proof(ChildFix.memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
constructor;[exact(code_row_sites root start Given Pre Hot St Hcode)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem read_set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ycg root start)more_extras ->Yfc lean_rate root start(Ykb few_pre) ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Yfp lean_rate root start Qbs5.scan_row ->
(forall f,List.In f table_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z /\QarC.Ytg(bodyof f)z /\(forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e)) -> List.Forall(Yfp lean_rate root start)read_set_rows.
Proof.
intros Given Pre Hot Scan Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)read_set_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in *;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g & Ig & Eg);destruct(YfA f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in *.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s /\QarC.Ytg body s /\(forall e,reached body s(Yh guestFn_get_code)e ->code_here e))by(rewrite Eb in At |- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(Ycg body s)more_extras)
by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(Yn _ _ _ _ _ _ At Ax))).
assert(P2:Yfc lean_rate body s(Ykb few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
assert(H2:Yfq witness_rate body s(QnC.Ydb Yh9))
by(intros f0 ps' b rt n0 D' Q;exact(YoE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
assert(S2:Yfp lean_rate body s Qbs5.scan_row)
by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
exact(proj1(List.Forall_forall _ _)(read_set_table_hold body s G2 P2 H2 S2(proj1 Rs)(proj1(proj2 Rs))(proj2(proj2 Rs)))(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Definition rest_rows:list YeT:=Eval vm_compute in List.filter(fun a:YeT=>negb(List.existsb(Yic(fst a))ready_ops))slab_rows.
Lemma rest_checked:List.forallb(row_in slab_rows)rest_rows=true.
Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Lemma rest_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Yfp lean_rate root start)slab_rows ->List.Forall(Yfp lean_rate root start)rest_rows.
Proof.
intro All;apply List.Forall_forall;intros a I;exact(proj1(List.Forall_forall _ _)All a(row_in_in _ _(proj1(List.forallb_forall _ _)rest_checked a I))).
Qed.
Definition open_rows:list YeT:=Eval vm_compute in List.app read_set_rows rest_rows.
Lemma open_rows_split:open_rows=List.app read_set_rows rest_rows.
Proof. match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
End OpenRowsFix.

Module DestructFix.
Import string mlstring panLang ffi Submission QSz.
Import lemmas asm Q9J panProps.
Import extra.
Import Classical words.
Import Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qab.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qao.
Import QKE QaaI Base Lia List.
Import Qade QNZ QaEP Qcr Qaa QaH.
Import QN QT.
Import QQ Qt9 Qh4 Qaxj QaRy Qazz Qa3H QaXs.
Import ListNotations QxZ QDW Q1e QJ Qnj QaTv QaB7 Qbs4 Qao5 Qbd4 Qbvt.
Import Qa3 Qts QE2 QcQL QdeR QbMn Qb7e Qcev Qaln QaGo.
Import panSem LiveTable ReadRowsFix SlabFix SubFix SetsFix SlabRowsFix OpenRowsFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Local Abbreviation deb:=(Yh guestFn_op_selfdestruct).
Definition scratch_row:YeT:=(strlit "htab_set",([top;top;top],scratch_fee)).
Definition YfPw:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in arm_spine lean_rate T X P(read_set_table T X P)scratch_row 60[]deb.
Definition YdrR:=Eval vm_compute in match YfPw with Some n=>n|None=>0 end.
Local Opaque arm_spine read_set_table.
Lemma destruct_checked:Yg1 YfPw YdrR=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition Ybqq:YeT:=(strlit "op_selfdestruct",([],YdrR)).
Lemma Yk3x {F}(s:state 64 F)value:mapped s ->Ye5u s ->has_heap s ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
YhV lean_rate s(Yh guestFn_htab_set)scratch_fee.
Proof.
intros M(tab & keys & nodes & ord & cap & size & stride & Small & Ready & T)Hp V o t k E Nt W A.
destruct(Qaln.Yg43 s t o(proj1 M)E A)as[v ->].
split;[|exact(proj2(Yip(Yh guestFn_htab_set)s t _ ltac:(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end)M Hp E eq_refl))].
exact(deletion_set_credit s t tab keys nodes ord cap size stride value v k lean_rate Small Ready M T V ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))E W).
Qed.
Lemma Yk31 {F}(x:state 64 F):code x=Yi ->Ye5u x ->Yfp lean_rate(Yh guestFn_htab_set)x scratch_row.
Proof.
intros Cx Ok ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd scratch_row]in *.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(Yh guestFn_htab_set,panLang.One)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Ds in D;injection D as <- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
assert(s=x)as ->.
{ refine(YJl(Yh guestFn_htab_set)x s _ _ Cx At);match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. }
refine(Yk3x x _ M Ok H _).
rewrite Lo;reflexivity.
Qed.
Theorem destruct_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Yfp lean_rate root start Qbs5.scan_row ->
(forall z,reached root start deb z ->slab_reads deb z /\QarC.Ytg deb z /\(forall e,reached deb z(Yh guestFn_get_code)e ->code_here e) /\Yc4g z) ->
Yfp lean_rate root start Ybqq.
Proof.
intros W Scan Rd ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd Ybqq]in *.
assert(D0:exists p sh0,FLOOKUP Yi(strlit "op_selfdestruct")=Some(p,(deb,sh0)))by(apply LiveTable.body_decl;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
destruct D0 as(p0 & s0 & D0);rewrite D0 in D;injection D as <- <- <-.
pose proof(walk_facts_at root start deb s W At)as Wg;pose proof Wg as(Given & Pre & Hot).
pose proof(op_rows_hold deb s more_extras Given)as Ts.
destruct(Rd s At)as(Sl & Se & Co & De).
assert(S2:Yfp lean_rate deb s Qbs5.scan_row)
by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
refine(YhDS lean_rate(op_rows more_extras)op_loops _ _ scratch_row deb s Ts(op_loops_hold _ _) (few_paid_hold deb s Given Pre Hot) (read_set_table_hold deb s Given Pre Hot S2 Sl Se Co)_
60 deb[]YdrR s(YhP _ _ destruct_checked) (lr0 _ _)M H(knows_none _ s)).
intros args y b ls rt L En;change(fst scratch_row)with(strlit "htab_set")in L,En.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as My.
assert(Here:YJ(panLang.Call(Some(None,None))(strlit "htab_set")args:prog 64)(strlit "htab_set")args)by(split;reflexivity).
pose proof(De _ _ _ _ _ _ L Here En)as Ok.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Bg:bodyof(strlit "htab_set")=Yh guestFn_htab_set)by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Bg in Eb;subst b.
exact(Yk31(set_locals ls(dec_clock y)) (proj1 My)Ok).
Qed.
End DestructFix.

Module TestFix.
Import Qa6g Qcr Qa2w QaRy Qa3H QaXs QaTv QaB7 Qbs4 Qao5 Qbd4.
Import Qbvt QE2 QbVB QbMn QaGo QcQM Qcz9 QcAc.
Import Qde3 string mlstring panLang ffi Submission QOT.
Import QSz QTl lemmas asm Q9J Q4e.
Import panSem panProps extra.
Import Classical.
Import words.
Import Qts Qa3 Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qab.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qaa QaH QJ.
Import QuR Qt9 QKE.
Import QnC QaaI Base QN QT Qnj.
Import Lia List Qi2.
Import QUx Qade QDW.
Import Q1e QNZ QaHd QaEP ListNotations Qaxj Qazz Qbi3 Qbmz QbIC LiveTable ReadRowsFix.
Import SlabFix SubFix SetsFix SlabRowsFix OpenRowsFix panSem.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Local Abbreviation isb:=(Yh guestFn_is_warm_address).
Definition test_row:YeT:=(strlit "is_warm_address",([top],Qcz9.test_fee)).
Definition YcDF:list mlstring:=[strlit "op_call";strlit "op_callcode";strlit "op_delegatecall";strlit "op_staticcall"].
Definition YcDG R f:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in test_spine lean_rate T X P(R T X P)test_row hcall 60[] (bodyof f).
Definition Ychq:list YeT:=Eval vm_compute in List.map(fun f=>(f,([]:list rng,match YcDG read_set_table f with Some n=>n|None=>0 end)))YcDF.
Local Opaque test_spine read_set_table.
Lemma YhTI:List.forallb(fun a:YeT=>List.existsb(Yic(fst a))YcDF &&(match fst(snd a)with[]=>true|_=>false end &&
Yg1(YcDG read_set_table(fst a)) (snd(snd a))))Ychq=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yhhy {F}(x:state 64 F):code x=Yi ->Yfd5 x ->Yfp lean_rate isb x test_row.
Proof.
intros Cx Ok ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd test_row]in *.
assert(Ds:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",panLang.One)],(isb,panLang.One)))by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Ds in D;injection D as <- <- _.
assert(s=x)as ->.
{ refine(YJl isb x s _ _ Cx At);match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. }
destruct Ok as(ev & rec & root & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & P).
exact(Ylxp lean_rate x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M H P).
Qed.
Local Opaque test_spine read_set_table op_rows op_loops few_paid lwalk hcall.
Theorem YhTJ {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Yfp lean_rate root start Qbs5.scan_row ->
(forall f,List.In f YcDF ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z /\QarC.Ytg(bodyof f)z /\
(forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e) /\YbNf(bodyof f)z) ->
List.Forall(Yfp lean_rate root start)Ychq.
Proof.
intros W Scan Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)YhTI a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in *;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g & Ig & Eg);destruct(YfA f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in *.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity);subst body.
pose proof(walk_facts_at root start(bodyof f)s W At)as Wg;pose proof Wg as(Given & Pre & Hot).
pose proof(op_rows_hold(bodyof f)s more_extras Given)as Ts.
destruct(Rd f Ig s At)as(Sl & Se & Co & Te).
pose proof(YhP _ _ Q3)as Q4;unfold YcDG in Q4;cbv zeta in Q4.
assert(S2:Yfp lean_rate(bodyof f)s Qbs5.scan_row)
by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
refine(YhhA lean_rate(op_rows more_extras)op_loops _ _ test_row hcall(bodyof f)s Ts(op_loops_hold _ _) (few_paid_hold(bodyof f)s Given Pre Hot) (read_set_table_hold(bodyof f)s Given Pre Hot S2 Sl Se Co)_
60(bodyof f) []n s Q4(lr0 _ _)M H(knows_none _ s)).
intros x sh0 g args q y b ls rt Mi L En.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as My.
pose proof(Te _ _ ls Mi L)as Ok.
assert(g=strlit "is_warm_address")as ->.
{ Local Transparent hcall.
unfold hcall in Mi;destruct args as[|[] [|]];try discriminate Mi;repeat match type of Mi with context[match ?v with _=>_ end]=>destruct v;try discriminate Mi end;
apply andb_true_iff in Mi as[Mi _];apply bool_decide_spec in Mi;exact Mi. }
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Bg:bodyof(strlit "is_warm_address")=isb)by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Bg in Eb;subst b.
exact(Yhhy(set_locals ls(dec_clock y)) (proj1 My)Ok).
Qed.
Open Scope N_scope.
Open Scope hol_string_scope.
Definition transient_mid T X P:=CopyLive.Yko lean_rate T X P 200[(strlit "extend_memory",[top]);(strlit "stack_push",[top]);(strlit "buffer_read",[top;top;top;top;top]);(strlit "op_push",[(0,32)]);(strlit "op_log",[(0,4)]);(strlit "jdel",[top;top]);(strlit "set_transient_storage",[top;top;top]);(strlit "op_tload",[]);(strlit "op_tstore",[]:list rng)] (StorageFix.empty_copy::List.app[QbIC.copy_row;QbIC.zero_row] (low_mid T X P)).
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Lemma transient_mid_hold:List.Forall(Yfp lean_rate root start) (transient_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
unfold transient_mid;apply CopyLive.YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|constructor;[apply StorageFix.empty_copy_ok|apply Forall_app;split;[exact(ChildFix.memory_rows_hold root start)|exact(low_mid_hold root start Given Pre Hot)]]].
Qed.
End Alive.
End TestFix.

Module DryTestFix.
Import string mlstring panLang ffi Submission QSz.
Import lemmas asm Q9J Q4e panProps.
Import extra.
Import Classical words.
Import Basic finite_map alist alignment option SourceAllocation list rich_list.
Import Qab QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import QKE QaaI Base Lia List.
Import QUx.
Import Qade QNZ QaEP Qcr Qaa QaH.
Import QN QT Qi2.
Import Qt9 Qaxj QaRy Qazz Qa3H ListNotations QDW.
Import Q1e QJ Qnj Qa3 Qts QE2 QbVB.
Import QbMn QaGo panSem QbIC QcQM Qcz9 QcAc Qde3 Qb7i LiveTable ReadRowsFix SlabFix.
Import SubFix SetsFix CodeFix SlabRowsFix OpenRowsFix TestFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Local Abbreviation isb:=(Yh guestFn_is_warm_address).
Definition YdsV:YeT:=Ykb DryPreFix.YclF.
Definition YcO0 T X P:=CopyLive.Yko lean_rate T X P 200(List.app QbVC.Yesz ((strlit "msg_new_scratch",[])::(strlit "child_message",Qyk.tops "child_message")::(strlit "stack_push",[top])::(strlit "stack_push_word",Qyk.tops "stack_push_word")::read_set_plan)) (YdsV::ChildFix.literal_zero::SignerFix.htab_set_row::Qbs5.scan_row::copy_row::zero_row::code_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition YclE:list YeT:=Eval vm_compute in List.map(fun f=>(f,([]:list rng,match YcDG YcO0 f with Some n=>n|None=>0 end)))YcDF.
Local Opaque CopyLive.Yko CopyLive.lwalk.
Lemma Yiyx:List.forallb(fun a:YeT=>List.existsb(Yic(fst a))YcDF &&(match fst(snd a)with[]=>true|_=>false end &&
Yg1(YcDG YcO0(fst a)) (snd(snd a))))YclE=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque test_spine read_set_table op_rows op_loops few_paid lwalk hcall Yko set_rows read_rows.
Lemma YiyE {F}(root:prog 64)(start:state 64 F):walk_facts root start ->Yfc lean_rate root start YdsV ->Yfp lean_rate root start Qbs5.scan_row ->
slab_reads root start ->QarC.Ytg root start ->
(forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->
List.Forall(Yfp lean_rate root start) (YcO0(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intros(Given & Pre & Hot)Dry Scan Rd St Hcode.
unfold YcO0;apply CopyLive.YCb;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(Yag9 _ _ _ _ Dry)|].
constructor;[apply ChildFix.literal_zero_ok|].
constructor;[exact(ChildFix.set_paid root start)|].
constructor;[exact Scan|].
pose proof(ChildFix.memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
constructor;[exact(code_row_sites root start Given Pre Hot St Hcode)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
Local Opaque YcO0.
Theorem Yiyy {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Yfc lean_rate root start YdsV ->Yfp lean_rate root start Qbs5.scan_row ->
(forall f,List.In f YcDF ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z /\QarC.Ytg(bodyof f)z /\
(forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e) /\YbNf(bodyof f)z) ->
List.Forall(Yfp lean_rate root start)YclE.
Proof.
intros W Dry Scan Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)Yiyx a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in *;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g & Ig & Eg);destruct(YfA f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in *.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity);subst body.
pose proof(walk_facts_at root start(bodyof f)s W At)as Wg;pose proof Wg as(Given & Pre & Hot).
pose proof(op_rows_hold(bodyof f)s more_extras Given)as Ts.
destruct(Rd f Ig s At)as(Sl & Se & Co & Te).
pose proof(YhP _ _ Q3)as Q4;unfold YcDG in Q4;cbv zeta in Q4.
assert(D2:Yfc lean_rate(bodyof f)s YdsV)by(intros ps' b sh' D' x vs' Ax;exact(Dry ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
assert(S2:Yfp lean_rate(bodyof f)s Qbs5.scan_row)
by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(Yn _ _ _ _ _ _ At Ax))).
refine(YhhA lean_rate(op_rows more_extras)op_loops _ _ test_row hcall(bodyof f)s Ts(op_loops_hold _ _) (few_paid_hold(bodyof f)s Given Pre Hot) (YiyE(bodyof f)s Wg D2 S2 Sl Se Co)_
60(bodyof f) []n s Q4(lr0 _ _)M H(knows_none _ s)).
intros x sh0 g args q y b ls rt Mi L En.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as My.
pose proof(Te _ _ ls Mi L)as Ok.
assert(g=strlit "is_warm_address")as ->.
{ Local Transparent hcall.
unfold hcall in Mi;destruct args as[|[] [|]];try discriminate Mi;repeat match type of Mi with context[match ?v with _=>_ end]=>destruct v;try discriminate Mi end;
apply andb_true_iff in Mi as[Mi _];apply bool_decide_spec in Mi;exact Mi. }
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Bg:bodyof(strlit "is_warm_address")=isb)by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
rewrite Bg in Eb;subst b.
exact(Yhhy(set_locals ls(dec_clock y)) (proj1 My)Ok).
Qed.
End DryTestFix.

Module KillRoundFix.
Import string mlstring panLang ffi Submission QTl lemmas asm.
Import Qaa8 Q0Z panProps extra.
Import Classical.
Import words.
Import QVi Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import QB9 QJv QLq QaaI.
Import Qael Q1d Base Lia List.
Import QNZ Qa6g.
Import Qcr QaH QN QT.
Import Qgi Qgl Qt9 Qa1.
Import Q3g Qarj ListNotations QDW Q1e QJ Qnj Qa2x panSem.
Import Qb7a QdUH Qb7f LiveTable DestructFix.

Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Theorem YfPk:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s) [Ybqq]).
Proof.
intros Sm Given;apply(YaKA 3).
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ ScanRoundFix.scan_in_rounds YkVe)(YaI _ _ rounds_slab(YaI _ _ Qb0T.rounds_destruct_sets Qb0T.rounds_no_code))) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe))).
intros input ctxt s0 k(((Scan & Rd) & Rs & Rx & Rn) & ((G & Pair) & Site & _) & E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(destruct_alive YU s(conj Gm(conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (List.Forall_inv(Scan s t At Run))_).
intros z Rz.
assert(Eb:Qcr.bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end).
pose proof(Rs Late s At(strlit "op_selfdestruct",255)ltac:(unfold YVB;cbn[List.In];tauto)z)as Sl.
pose proof(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z)as Se.
pose proof(Rn s At z)as Co.
cbn[fst]in Sl,Se;rewrite Eb in Sl,Se,Co.
refine(conj(Sl Rz)(conj(Se Rz)(conj _(Rd Late s At z Rz)))).
intros e Ce;destruct(Co Rz e Ce).
Qed.
End KillRoundFix.

Module FocusFix.
Import string mlstring panLang ffi Submission QJ9 QOT.
Import QTl lemmas asm Q9J Q4e.
Import panSem panProps extra.
Import Classical words.
Import QIB.
Import Basic finite_map alist alignment.
Import option SourceAllocation list rich_list Qex.
Import QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations.
Import SourceSemantics SubmissionModel Qca Qyh.
Import QKE QnC QaaI.
Import Base Lia List.
Import Qyy QUx QxZ QDW Qade Qay.
Import QaH Qbp QiU Qor QN QJ Qi2.
Import QwZ QPT QuR QAI QG9 QQ Qt9 QiJ Qh4.
Import Qts Qqg Qnj QaK Qa1 Qdi Qac Qyk Q1e Qaxj Qazz Qb7i QNZ.
Import QaHd QaEP Qbi3 Qbmz ListNotations QbIC QcQT LiveTable ReadRowsFix SlabFix SetsFix.
Import SlabRowsFix OpenRowsFix DestructFix TestFix DryTestFix ArmFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known Yeg walk awalk lwalk op_rows op_loops YkZ Ypt Yko grow.
Inductive branch:=WithPair|NoCall|DryPath|DryCall.
Definition tags(active:branch):list N:=match active with
 | NoCall=>[255;49;63;59;60;71;93;92] |DryCall=>[241;242;244;250]|_=>Qcz2.focal_bytes end.
Definition ranges_for active:=List.map(fun k=>(k,k))(tags active).
Definition tested(active:branch):=match active with WithPair=>Ychq | NoCall=>[] | _=>YclE end.
Definition cost active:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(List.app(List.app(tested active) (DestructFix.Ybqq::open_rows)) (transient_mid T X P))) (ranges_for active).
Definition other_mid:=Eval vm_compute in HeapPairing.value(cost NoCall).
Definition pair_mid:=Eval vm_compute in HeapPairing.value(cost WithPair).
Definition dry_mid:=Eval vm_compute in HeapPairing.value(cost DryPath).
Definition short_mid:=Eval vm_compute in HeapPairing.value(cost DryCall).
Definition amount active:=match active with WithPair=>pair_mid | DryCall=>short_mid | NoCall=>other_mid | DryPath=>dry_mid end.
Definition price active:=139+amount active.
Definition low_quick_price:=Eval vm_compute in 139+pair_mid.
(* The paired opener has 44998 units. 458 middle quotes and a deposit
   together use at most 459 * 98 = 44982 of them. *)
Definition dry_price:=Eval vm_compute in
 N.max (139+N.max dry_mid other_mid) ((low_quick_price+457)/458).
Lemma other_limit:price NoCall<=dry_price.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma dry_limit:price DryPath<=dry_price.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition call_price:=Eval vm_compute in 139+short_mid.
Local Opaque cost.
Lemma dry_checked active:Yg1(cost active)(amount active)=true.
Proof. destruct active;vm_cast_no_check(eq_refl true). Qed.
Local Opaque cost op_rows op_loops Q1e.lwalk few_paid transient_mid open_rows.
Section Round.
Variable active:branch.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)more_extras.
Hypothesis Pre:Yfc lean_rate root start(Ykb few_pre).
Hypothesis Hot:Yfq witness_rate root start(QnC.Ydb Yh9).
Hypothesis Calls:List.Forall(Yfp lean_rate root start) (List.app(tested active) (DestructFix.Ybqq::open_rows)).
Lemma low_ranges:List.forallb(fun v=>List.existsb(fun a=>insideb a v) (ranges_for active)) (tags active)=true.
Proof. destruct active;match goal with |- _ = ?rhs => vm_cast_no_check(eq_refl rhs) end. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a(ranges_for active) ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->YhV lean_rate s dispatcher (amount active).
Proof.
intros Ia Site M H Kn.
destruct(YQJ _ _ _ a(YhP _ _(dry_checked active))Ia)as(j & Q & Le).
exact(YBy _ _ _ _ _(YJW _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (proj2(List.Forall_app _ _ _) (conj Calls(transient_mid_hold root start Given Pre Hot)))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem dry_opcodes s t k:reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
~YbM s t k ->forall b0 i0,List.In(w2n b0) (tags active) ->YAM s t b0 i0 ->
k+lean_rate*room t<=price active+lean_rate*room s.
Proof.
intros At M Heap Run W NC b0 i0 Seen(pc0 & Pc0 & F0 & _).
destruct(Yip _ s t None YamV M Heap Run eq_refl)as[Down Ht].
pose proof low_ranges as All.
destruct(Ynt s t k(proj1 M)Run W)as[Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=Ybj(Ya2 s)pc)in *;set(entry:=YaY at_call(w2w b))in *.
destruct(YgY at_call u _ j' (proj1 M)Byte Go J')as(z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YP _ _ _ _ E(M:mapped entry)).
pose proof(YZv YI 3 _ _ YajH(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(Yip _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YavJ Mz Hz Handler eq_refl)). }
destruct Cost as(Cost & r & E & Nt & Rs & Low).
pose proof(Qyh.Yj3 s pc0 pc b0 b Pc0 Pc F0 Byte)as Eq.
rewrite Eq in Seen.
pose proof(proj1(List.forallb_forall _ _)All(w2n b)Seen)as Rg.
apply List.existsb_exists in Rg as(a & Ia & Ha).
pose proof(YlC root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yis root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YfA y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as <-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Yawk a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);unfold price;lia.
Qed.
End Round.
End FocusFix.

Module CallRoundFix.
Import string mlstring panLang ffi Submission QTl lemmas asm.
Import Qaa8 Q0Z panSem panProps extra.
Import Classical words.
Import QVi Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qex pan_commonProps Ast HostMemory GasLimit Challenge NatE.
Import Observations SourceSemantics SubmissionModel QG.
Import QB9 QJv QLq QaaI Qael Q1d Base.
Import Lia List Qyy QUx.
Import QaH QN QT.
Import QJ Qgi Qgl Qt9.
Import Qts Qnj Qa1 Q3g Q1e Qb7i QcQV QDW Qazz Qarj.
Import QNZ QaHd ListNotations Qbi3 Qb7a Qb0R Qbmz Qbs3 QbIC QarC Qb0S QcAc LiveTable.
Import SlabRowsFix OpenRowsFix TestFix FocusFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Qts.walk Q1e.lwalk.
Section Premises.
Hypothesis Sm:YyE YU(Yh guestFn_destroy_storage)Yqd.
Hypothesis Given:Ys9 Yi8.
Lemma op_code f:List.In f op_names ->exists c,List.In c YVB /\fst c=f.
Proof.
intro I;unfold op_names in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)|exists(strlit "op_selfbalance",71)|exists(strlit "op_selfdestruct",255)];(split;[unfold YVB;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma set_op_code f:List.In f set_ops ->exists c,List.In c QarC.Y89 /\fst c=f.
Proof.
intro I;unfold set_ops in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)];(split;[unfold QarC.Y89;cbn[List.In];tauto|reflexivity]).
Qed.
Theorem calls_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s)open_rows).
Proof.
apply(YaKA 3).
refine(Yb9 _ _ _(YaI _ _ ScanRoundFix.scan_in_rounds(YaI _ _(YaI _ _(YaI _ _(YaI _ _ rounds_slab rounds_read)QarC.Yb9N) (YaI _ _ rounds_read_sets(YaI _ _(YaI _ _ Qb0T.rounds_destruct_sets Qb0T.rounds_no_code) (YaI _ _ Qb0S.rounds_call_codes Qb0S.rounds_read_codes)))) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe)) )).
intros input ctxt s0 k(Scan & (((Rd & Rr) & Rs) & (Rt & (Rx & Rn) & Rc & Re)) & ((G & Pair) & Site & _) & E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
assert(Slab:forall f,List.In f op_names ->forall z,reached YU s(Qcr.bodyof f)z ->QaGo.slab_reads(Qcr.bodyof f)z)
by(intros f I z Rz;destruct(op_code f I)as(c & Ic & <-);exact(Rd Late s At c Ic z Rz)).
assert(Sets:forall f,List.In f set_ops ->forall z,reached YU s(Qcr.bodyof f)z ->QarC.Ytg(Qcr.bodyof f)z)
by(intros f I z Rz;destruct(set_op_code f I)as(c & Ic & <-);exact(Rs Late s At c Ic z Rz)).
rewrite open_rows_split;apply List.Forall_app;split.
- refine(read_set_rows_alive YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (List.Forall_inv(Scan s t At Run))_);intros f I z Rz.
change(List.In f(List.app reader_names(List.app set_ops[strlit "op_selfdestruct"])))in I;apply List.in_app_iff in I as[I|I];[|apply List.in_app_iff in I as[I|[<-|[]]]].
+ apply List.in_map_iff in I as(c & <- & Ic);exact(conj(Rr Late s At c Ic z Rz)(conj(Rt Late s At c Ic z Rz)(Re Late s At c Ic z Rz))).
+ refine(conj(Slab f _ z Rz)(conj(Sets f I z Rz)_));[|destruct(set_op_code f I)as(c & Ic & <-);exact(Rc Late s At c Ic z Rz)].
cbn[set_ops List.map List.In]in I;unfold op_names;cbn[List.map List.In];tauto.
+ refine(conj(Slab _ _ z Rz)(conj(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z Rz)_));[unfold op_names;cbn[List.map List.In];tauto|].
intros e Ce;destruct(Rn s At z Rz e Ce).
- exact(rest_rows_alive _ _(slab_rows_alive YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Slab Sets)).
Qed.
End Premises.
Theorem YhTK:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
List.Forall(Yfp lean_rate YU s)Ychq).
Proof.
intros Sm Given;apply(YaKA 3).
refine(Yb9 _ _ _(YaI _ _ ScanRoundFix.scan_in_rounds(YaI _ _(YaI _ _ rounds_slab(YaI _ _ Yb9N(YaI _ _ rounds_call_codes YgYX))) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe)))).
intros input ctxt s0 k(Scan & (Rs & Rx & Rn & Rt) & ((G & Pair) & Site & _) & E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
refine(YhTJ YU s(conj Gm(conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (List.Forall_inv(Scan s t At Run))_).
intros f I z Rz.
assert(Code:exists k0,List.In(f,k0)Y89)by(cbn in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn;eauto 6).
destruct Code as(k0 & Ic).
exact(conj(Rs Late s At(f,k0) (YcaH _ Ic)z Rz)(conj(Rx Late s At(f,k0)Ic z Rz)(conj(Rn Late s At(f,k0)Ic z Rz)(Rt Late s At(f,k0)Ic z Rz)))).
Qed.
Section TestPremises.
Hypothesis Sm:YyE YU(Yh guestFn_destroy_storage)Yqd.
Hypothesis Given:Ys9 Yi8.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>Qcz2.focused_split QG.entry_call(set_clock k s0)lean_rate low_quick_price).
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _(KillRoundFix.YfPk Sm Given) (YaI _ _(calls_in_rounds Sm Given) (YhTK Sm Given)))))).
intros input ctxt s0 k(((G & Pair) & Site & _) & E & Kill & Calls & Test)s t j b i At M Heap Run W NC Seen Op.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(dry_opcodes WithPair YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run) (List.Forall_cons _(List.Forall_inv(Kill s t At Run)) (Calls s t At Run))))s t j(reached_root _ _)M Heap Run W NC b i Seen Op).
Qed.
End TestPremises.
End CallRoundFix.

Module DryRoundFix.
Import string mlstring panLang ffi Submission QTl lemmas asm.
Import Qaa8 Q0Z panSem panProps extra.
Import Classical words.
Import QVi Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0k QB9.
Import QJv QLq QaaI Qael Q1d Qauy Qauf Base.
Import Lia List Qyy QUx.
Import QaH QN QT.
Import QJ Qgi Qgl Qt9.
Import Qts Qnj Qa1 Q3g Q1e QDW QNZ QaHd ListNotations Qb7a.
Import Qde6 QcQT QdUI QarC Qb0S QcAc QdUK LiveTable.
Import DryTestFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Qts.walk Q1e.lwalk.
Theorem Yiyz:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->
~QaPG.checked YU(Q0k.more 3 s) ->List.Forall(Yfp lean_rate YU s)YclE).
Proof.
intros Sm Given;apply(YkWI 3 _ _ _(fun s=>~QaPG.checked YU s)).
refine(Yb9 _ _ _(YaI _ _ ScanRoundFix.scan_in_rounds(YaI _ _(YaI _ _ rounds_slab(YaI _ _ Yb9N(YaI _ _ rounds_call_codes YgYX))) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds))YJe)))).
intros input ctxt s0 k(Scan & (Rs & Rx & Rn & Rt) & ((G & Pair) & Site & _) & E)Late s t At Run ND.
pose proof(more_from s(G s At) (Site s At))as Gm.
refine(Yiyy YU s(conj Gm(conj(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (OpcodeFix.pre_entry _ _ _(DryPreFix.YiyB _ _(G s At) (YiyC _ s(Pair s t At Run)ND))) (List.Forall_inv(Scan s t At Run))_).
intros f I z Rz.
assert(Code:exists k0,List.In(f,k0)Y89)by(cbn in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn;eauto 6).
destruct Code as(k0 & Ic).
exact(conj(Rs Late s At(f,k0) (YcaH _ Ic)z Rz)(conj(Rx Late s At(f,k0)Ic z Rz)(conj(Rn Late s At(f,k0)Ic z Rz)(Rt Late s At(f,k0)Ic z Rz)))).
Qed.
End DryRoundFix.

Module KillDebit.
Import Qas QgS.
Import Qbgm ListNotations.
Import Qkk.
Import QrR.
Import Qnj.
Import QaHM.
Import Qatm.
Import Qai2.
Import QaaE.
Import Qarj QaKG QaSG QaE8.
Import QaBX QaKL QaX2 Qao5.
Import QaEK Qa1i Qatz QaBW.
Import Qa1k Qarv.
Import Qsq QaGe QaC7.
Import QaY5 Qa2y Qapf Qa14 QaTv QaMY.
Import Qa3F.
Import ffi extra Submission Relations lemmas asm alist alignment option ZArith SourceAllocation pan_commonProps list rich_list FunctionalExtensionality PropExtensionality.
Import List byte QS3 QQS QHw.
Import Qwy.
Import QE0.
Import QPY.
Import QKD GasLimit Challenge NatE Observations SubmissionModel Classical_Prop.
Import Qhn.
Import Qcr QZ.
Import Qk8.
Import Qgi Qgl QjV Qij QrO.
Import QE1 QI0 QGk QC8 Qa1.
Import QGx QE2.
Import Parameters.
Import QaB7 QaGo QxE Base.
Import Classical words finite_map string mlstring panLang panProps Ast SourceSemantics HostMemory Quj QeD.
Import QeJ QaK Qcc QaE QbQ Qaj.
Import QQ QbS Qab Qkv QlB Qai Qsl QJ Qac Qag Qsv.
Import Qmz Qi0 Qaa QN QG.
Import QpW Qot QT QaG QEk Qzj QcC QgD QeR QdY Qeg QnK.
Import Qlk Qs7 QJC Qb7e panSem.
Import QdUH Qdfi QdUS QC8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition debit(h:S):=forall ev v t,YD h ev ->
evaluate(opcode,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Definition in_rounds(start:S):=forall h,reached QG.entry_call start YU h ->forall z,reached YU h opcode z ->debit z.
Theorem low_YitI input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
eval s Yan=Some(ValWord(n2w 255)) ->late_run lower Yz s ->
reached Yz s opcode h ->Yl h=Yl s ->debit h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Ysf x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }

intros a v t Ea Run.
assert(G:globals h=globals x)by(rewrite <-Eg;exact(f_equal(@globals 64 _)Eq)).
unfold YD in Ea,Ev;rewrite G,Ev in Ea;injection Ea as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(N.le_trans _ _ _ _ (YkOs h t ev v lower(path_mapped _ _ _ _ Ms Hit)ltac:(unfold YD;rewrite G;exact Ev)Fr _ Run(QnK.late_reached _ _ _ _ _ Late Hit _ _ Run))).
- lia.
- intros site f args u body ls rt v0 z I At Here En Cal2 L i J.
refine(Yi9E input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower
D Site U Prior Ms(reached_root _ _)Fetch(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))Ta(proj1(proj2 Layout))(proj1 Layout)_ Indexed Jn Log h site f args u body ls rt v0 z Hit Eq I At Here En Cal2 L _ _).
+ destruct(evaluate(Yz,s))as[r w]eqn:Rn;exact(Late _ _ Rn).
+ destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem low_YisR:covered_starts(fun _ _ s0 r=>YlS 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h opcode 255 ->debit h).
Proof.
unfold opcode_place.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds YuI)).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(low_YitI input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem low_YkVe:
covered_starts(fun _ _ s0 k=>YlS 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YU h ->
forall z,reached YU h opcode z ->debit z).
Proof.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ stopped_rounds low_YisR))).
intros input ctxt s0 r((D & C0 & _) & Stopped & Codes)E h At z Rz.
set(start:=set_clock r s0)in *.
destruct(YFV start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=Yi)by exact(Yny start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof destruct_table_check as Ck;cbv zeta beta in Ck;set(f:=strlit "op_selfdestruct")in *;set(k:=255)in *;change opcode with(bodyof f)in *.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck & Th) & Ex) & F1) & F2) & F3) & F4).
destruct(Yw1[f](YwC f)(Yx5 f)Th YU h _ z Ch Ex Rz F4)as(g & c & y & args & b & ls & rt & N & Ac & Here & En & In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Yny h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YCl(Yaa3(bodyof f)) (bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(YKx _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc & Site & Stop & Fetch & Hit & Eq).
refine(Codes E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.

Lemma raised_rounds:covered_starts(fun _ _ s0 k=>in_rounds(set_clock(k+3)s0)).
Proof. refine(YaAr 3 (fun _ _ s0 r=>in_rounds(set_clock r s0)) _ low_YkVe _);intros i c s k _ H;exact H. Qed.

End KillDebit.

Module ShortStorage.
Local Opaque panSem.evaluate QN.Yi Ast.guestAst QaH.source_work.
Import Base Classical.
Import words.
Import finite_map list.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qa3 Qao Qd7 QeV Qby QJ QT QQ.
Import Qap Qij.
Import Qaqw Qxu QEj Qis Qnf.
Import extra.
Import panProps.
Import Qxu QEj Qaqw QT Qt5 Qap Qij Qnf QeV Qd7 QJ Qis Qa3 Qby.
Import Qao QgS.
Import QQ.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map list.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qxu QEj Qaqw QT Qt5 Qap Qij Qnf QQ QeV Qd7 Qao QJ Qis Qa3 Qby.
Import list.
Import Qa3 Qao Qd7 QeV Qby QJ QT QQ.
Import Qap Qij.
Import Qaqw Qxu QEj Qis Qnf.
Import QgS.
Import QR3.
Import QaH Qay Qb6 Qdn.
Import Q3F.
Open Scope N_scope.
Import ListNotations.
Import QIH.
Import QcQb Qaq2 QqD.
Definition YhnT:=List.fold_left YarZ[strlit "htab_has";strlit "is_warm_storage_key"] TableFix.seed.
Lemma YlKg F:@Ydk F(YaZ YhnT).
Proof.
exact(Ya58 F _ _ TableFix.seed_ok).
Qed.
Definition early_table(f:funname):=if bool_decide(f=strlit "get_storage") || bool_decide(f=strlit "warm_storage_key")then None else YaZ YhnT f.

 
Lemma early_table_sound F:@Ydk F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct(_ || _)%bool;[discriminate|exact(@YlKg F f args p sh n L)]. Qed.
Local Opaque early_table.
Definition load_early:=Eval vm_compute in match before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sload)=Some load_early.
Proof. match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end. Qed.
Lemma store_early_checked:before Ysa 100 early_table Yaf1[] (Yh guestFn_op_sstore)=Some store_early.
Proof. match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end. Qed.

Local Definition scratchStart:N:=2952790016.
 
Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:
List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart ->
(forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->
YhM h ev rec ->spendable h ev<100 ->
before Ysa 100 early_table Yaf1[] (Yh fn)=Some n ->
evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YI(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YFM)by(unfold YFM;cbn[List.In]in *;tauto).
assert(Sites:forall o site f args,Yaf1 f=true ->YJ site f args ->
Yha(Yh fn)h(YWi h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Yaf1 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(Yb5F _ h ev rec M Fr Gap o site f args _ Here).
unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(Yb5N _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(Ywn fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(YaI6 h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu(strlit "is_warm_storage_key")=true)by(match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z rv kaddr C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
apply(YaI6 h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(YecL Ysa 100 early_table Yaf1(Yh fn)h ev(YWi h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(YaPX h ev rec o x y Eq).
- intros o x W;exact(Ycu7 h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.Qis.YbgE(Yh fn)h(YWi h ev rec o)(YaPX h ev rec o)(proj1 M)Yaf1(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End ShortStorage.

Module StorageEnd.
Import lemmas asm extra finite_map alist alignment option SourceAllocation list rich_list Qyh.
Import QT QaK Qak.
Import Qaj QQ Qex.
Import Qab.
Import Qk8.
Import Lia ffi pan_commonProps List Base Classical words string mlstring panLang panSem panProps Ast HostMemory.
Import GasLimit Submission Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import Qaa QN Q3k.
Import QFj QGB Qaz QRi Qay QaH QJ Qbp QgZ.
Import Qca Qa1 Qdi Qor Q3E QEj Qis.
Import QIH QPT QIA.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QKe ShortStorage.
Definition storage_cheap:=Eval vm_compute in N.max(YYC 84+(4+load_early)) (YYC 85+(4+store_early)).
Lemma load_route_steps:YfR(n2w 84:word 64)dispatcher=Some(YYC 84,Some(YkV(strlit "op_sload"))).
Proof. match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end. Qed.
Lemma store_route_steps:YfR(n2w 85:word 64)dispatcher=Some(YYC 85,Some(YkV(strlit "op_sstore"))).
Proof. match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end. Qed.
Lemma load_steps_bound:YYC 84+(4+load_early)<=storage_cheap.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma store_steps_bound:YYC 85+(4+store_early)<=storage_cheap.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU x ->
evaluate(YU,x)=(None,y) ->source_work YI YU x=Some i ->~YbM x y i ->
List.In(w2n b) [84;85] ->eval x(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2 x)pc in
eval en Yan=Some(ValWord(w2w b)) ->source_work YI dispatcher(YaY en(w2w b))=Some j ->
Yag4 x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev & rec & Al & Fr & Gap & Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlC _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ynt x y i(proj1 Mx)Run W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YcUX x y i(proj1 Mx)Run W)as[Clean|(p & b' & z & j2 & P1 & F1 & J2 & Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as <-.
pose proof(Yj3 x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yclo input ctxt s0 k en D Site)as(bs & kb & Bs & Key & Fit & Fits).
change(w2n Qae.Yy)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv & E & _)|(exn & h & E & _)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r & Ran & Nt).
assert(One:forall v f body n,w2n b=v ->YfR(n2w v:word 64)dispatcher=Some(YYC v,Some(YkV f)) ->
FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->
before Ysa 100 early_table Yaf1[] (Yh body)=Some n ->j<=YYC v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in *.
pose proof(YTs _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in *.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qby.sk_key=Some(ValWord(YE bs))).
{ intros p u0 Here;pose proof(Yn _ _ _ _ _ _ Body Here)as Path.
destruct(Ylm input ctxt s0 k en p u0 D Site Path)as(b1 & B1 & Sk).
rewrite(YDW en u0 _(proj1 Me)Path),Bs in B1;injection B1 as <-;exact Sk. }
pose proof(YkK _ _ _ Route(YaY en(n2w v))eq_refl)as(_ & Eq & Price).
rewrite Eq in Ran.
destruct(YaQ YI(YkV f)(YaY en(n2w v)))as(l & L);rewrite L,J in Price.
assert(j=YYC v+l)by exact(Yc94 _ _ Price);subst j.
destruct(YeL2 f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' & u' & h' & E' & Nt' & H' & Le).
pose proof(poor_handler body h u' ev rec kb(YE bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All
(YvK x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end.
Qed.

End StorageEnd.

Module PoorFix.
Import Base Classical words alignment lemmas finite_map list extra string mlstring asm panLang panSem panProps Ast SourceSemantics Parameters HostMemory GasLimit ffi Challenge NatE SubmissionModel Observations List Lia.
Import ListNotations.
Import QDV QEj QFj QIA QIH QKe QN QPT QR3 QT QY QZ Qa1 Qa3 QaE QaH.
Import QaK Qak Qao Qap Qay Qb6 Qb8 QbA QbF Qbp Qca Qd7 Qdi Qdn QeV QgZ.
Import Qh1 Qi2 Qis Qor Qp2 Qxu Qyh.
Import Qis QIH QIA QKe Q3H Qd7 QeV QgS QEj QR3 Qay QaH Qb6 Qdn QbF Qp2 QaE QFC QZ Qh1 QJ Qao Qb8 QbA Qa3 Qap Qbp QgZ QPT QT QQ QN Qi2 Qbe QCj Qab Q3F Qbp QPT QN QT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition early_names:=List.map strlit["htab_has";"is_warm_address";"access_gas_cost"].
Definition early_table(f:funname):=if List.existsb(Yic f)(List.map strlit["warm_after_charge";"warm_address";"u256_to_be32";"ext_code_of";"get_account";"pc_add";"set_retdata"])then None
else YaZ(List.fold_left Qaq2.YarZ early_names TableFix.seed)f.
Lemma early_table_sound F:@Ydk F early_table.
Proof.
intros f ps p sh n D;unfold early_table;destruct(List.existsb _ _);[discriminate|].
exact(Qaq2.Ya58 F early_names TableFix.seed TableFix.seed_ok _ _ _ _ _ D).
Qed.
Definition Yaol f:=Ytc f ||arithmetic_reader 8 f ||bool_decide(f=strlit "to_address_masked") ||bool_decide(f=strlit "extend_memory_cost2").
Lemma masked_stack {F}(s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n addr+8<=w2n ev+240 ->memory t addr=memory s addr) ->
Yaw s ev rec ->Yaw t ev rec.
Proof.
intros(Lo & Roof & _)Gap Gk Mem((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YD;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybd in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold YD in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold YD;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in *.
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.

Theorem Yka8 {F} fn(h t:state 64 F)ev rec n r k:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
YhM h ev rec ->spendable h ev<100 ->
before Ysa 100 early_table Yaol[] (Yh fn)=Some n ->
evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YI(Yh fn)h=Some k ->k<=n.
Proof.
intros M Fr Gap Live Poor Quote Run Nt Paid.
assert(Sites:forall o site f args,Yaol f=true ->YJ site f args ->
Yha(Yh fn)h(YWi h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Yaol in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(Yb5F _ h ev rec M Fr Gap o site f args _ Here).
unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(Yb5N _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f;intros x b ls rt r0 z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Silent:Yeu(strlit "to_address_masked")=true)by(vm_cast_no_check(eq_refl true)).
destruct(YcG _ _ _ _ _ _ _ _ C Silent En Body Flow)as(rv & ->).
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
pose proof(Qij.lookup_body x _ _ _ _ _ _ _ _ C En D)as ->.
destruct W as((Stack & Obs) & Meter).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Ywr (set_locals ls(dec_clock x)) z ev rv C (proj1(proj1 Stack))
 ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G & Mem).
assert(Next:Yaw z ev rec).
{ refine(masked_stack x z ev rec Fr Gap _ _ Stack).
- intros k0 _;rewrite G;reflexivity.
- intros a A;exact(Mem a(or_introl A)). }
split;[split;[exact Next|]|apply(Yph o x z ev rec Meter Next)].
+ intros a A;rewrite <-(Obs a A);apply Mem.
destruct A as[[(off & Small & ->)|High]_];[left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|right;lia].
+ intros i I;unfold Yj;apply Mem;left;destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply bool_decide_spec in Ch;subst f;intros x b ls rt r0 z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Silent:Yeu(strlit "extend_memory_cost2")=true)by(vm_cast_no_check(eq_refl true)).
destruct(YcG _ _ _ _ _ _ _ _ C Silent En Body Flow)as(rv & ->).
assert(D:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
pose proof(Qij.lookup_body x _ _ _ _ _ _ _ _ C En D)as ->.
destruct(Yj(set_locals ls(dec_clock x))ev 32)as[len]eqn:Cell.
destruct(Qnv.YS9(set_locals ls(dec_clock x))z ev len rv C(proj1(proj1(proj1(proj1 W))))Cell Body)as(Mm & Gg).
exact(YaPX h ev rec o x z(f_equal2 Datatypes.pair Mm Gg)W). }
refine(YecL Ysa 100 early_table Yaol(Yh fn)h ev(YWi h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(Qa3.lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(YaPX h ev rec o x y Eq).
- intros o x W;exact(Ycu7 h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.Qis.YbgE(Yh fn)h(YWi h ev rec o)(YaPX h ev rec o)(proj1 M)Yaol(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
Definition cost:N:=508372712752.
Theorem early input ctxt s0 k(x y:S)i j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU x ->
evaluate(YU,x)=(None,y) ->source_work YI YU x=Some i ->~YbM x y i ->
List.In(w2n b)[255;92;93;49;63;59;60;241;242;244;250] ->eval x(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2 x)pc in
eval en Yan=Some(ValWord(w2w b)) ->source_work YI dispatcher(YaY en(w2w b))=Some j ->
Yag4 x ->j<=cost.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev & rec & Al & Fr & Gap & Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlC _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YcUX x y i(proj1 Mx)Run W)as[Clean|(p & b' & z & j2 & P1 & F1 & J2 & Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as <-.
pose proof(Yj3 x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv & E & _)|(exn & h & E & _)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r & Ran & Nt).
assert(One:forall v f body n,w2n b=v ->YfR(n2w v:word 64)dispatcher=Some(YYC v,Some(YkV f)) ->
FLOOKUP Yi f=Some([],(Yh body,One)) ->
before Ysa 100 early_table Yaol[] (Yh body)=Some n ->j<=YYC v+(4+n)).
{ intros v f body n Byte Route Fn Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in *.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in *.
pose proof(YkK _ _ _ Route(YaY en(n2w v))eq_refl)as(_ & Eq & Price).
rewrite Eq in Ran.
destruct(YaQ YI(YkV f)(YaY en(n2w v)))as(l & L);rewrite L,J in Price.
assert(j=YYC v+l)by exact(Yc94 _ _ Price);subst j.
destruct(YeL2 f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' & u' & h' & E' & Nt' & H' & Le).
pose proof(Yka8 body h u' ev rec n r' h' (Me:mapped h)Fr Gap
(YvK x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_selfdestruct))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 255 (strlit "op_selfdestruct") guestFn_op_selfdestruct n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_tload))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 92 (strlit "op_tload") guestFn_op_tload n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_tstore))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 93 (strlit "op_tstore") guestFn_op_tstore n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_balance))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 49 (strlit "op_balance") guestFn_op_balance n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_extcodehash))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 63 (strlit "op_extcodehash") guestFn_op_extcodehash n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_extcodesize))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 59 (strlit "op_extcodesize") guestFn_op_extcodesize n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_extcodecopy))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 60 (strlit "op_extcodecopy") guestFn_op_extcodecopy n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_call))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 241 (strlit "op_call") guestFn_op_call n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_callcode))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 242 (strlit "op_callcode") guestFn_op_callcode n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_delegatecall))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 244 (strlit "op_delegatecall") guestFn_op_delegatecall n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
- let a:=constr:(before Ysa 100 early_table Yaol[] (Yh guestFn_op_staticcall))in
  let n:=constr:(match a with Some v=>v|None=>0 end)in
  refine(N.le_trans _ _ _(One 250 (strlit "op_staticcall") guestFn_op_staticcall n (eq_sym H) _ _ _) _);
  [match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end
  |vm_cast_no_check(eq_refl(Some n))|apply N.leb_le;vm_cast_no_check(eq_refl true)].
Qed.

End PoorFix.

Module PoorCallFix.
Import QFj QKe QIA Qdi QhR QbQ QJ QN QdC Qbp QgZ.
Import QaH.
Import Base Classical words alignment lemmas finite_map list extra string mlstring asm panLang panSem panProps Ast SourceSemantics Parameters HostMemory GasLimit ffi Challenge NatE SubmissionModel Observations List Lia.
Import ListNotations.
Import Q0b Q20 Q3D Q3Y Q4Q QDH QEA QEj QEv QHL QIA QN QSU QT QY9 QZR.
Import Qa1 Qa5 Qa7l Qa91 QaE QaK QaLl QaN QaWt QaZt Qaa Qac Qai Qaj Qak Qap.
Import QapH QasW Qaw Qay Qb8 QbF QbK QbQ QbS QbZ Qbh Qbj Qbvr Qc6 QcO Qca.
Import Qcc Qcy QdA Qdi Qek Qet Qgd Qgx QhR Qho QiD Qju Qk8 Qkf Qkm QlB.
Import Qlg Qo3 Qor QpW QsD QvZ Qyh Qyi Qzj Qzy.
Import Q3Y Qbvr QaZt Qbyh QIA QJ Qbp QhR Q20 QdA QbE QgS Qbh Qcc QbK QaE QbF Qap Qab Qek QaK Qkf QcO Qzy QDH Qor Qaa QQ Qu4 QaQ Qb8 Qa5 QG Qkv QbQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition low_YdlD {F}(x y:state 64 F)n:=(YatT(dec_clock x)y /\exists m,Yfv y m /\m+98<=n) \/
(exists m l,frames x l /\frames y(Datatypes.S l) /\Yfv y m /\m+98<=n) \/(YatT(dec_clock x)y /\cold y /\exists b j h,Ysm(dec_clock x)y(opcode_failed b j h)).
Theorem low_Yfzb input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
eval en Yan=Some(ValWord(w2w byte)) ->
YbL start x ->Y7 x ->Yln x ->reached QG.entry_call start Ycc x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yfv x credit ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
(forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->
clock y<=clock u ->mapped en ->Yaw x ev rec ->YhM en ev rec ->Yab en ev ->YG ev ->w2n rec+104<=w2n ev ->
(forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->Ybuo en ev rec z) /\
(forall z exn,evaluate(dispatcher,YaY en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->YatV en u ev rec)) ->
forall e,Ysm(dec_clock x)y e ->YSd e ->YSm e=false ->YR0 e=false ->
low_YdlD x y credit.
Proof.
intros D start NR Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(Y0e _ _)Pot)as(d & Input).
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YlC _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya4 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:YhM en ev rec).
{ refine(YvK x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
assert(Em:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yej x en ev eq_refl Buf)Fr Gap)as(Success & Failure).
destruct(YHh(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaK(dec_clock x)ev rec tail)by exact(conj E(conj R(Qkv.Yim x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:YatV en(Yl y)ev rec ->spendable y ev+98<=spendable(dec_clock x)ev ->low_YdlD x y credit).
{ intros(Obs & _ & Et & Rt & _)Debit;left;split.
2:{ assert(Bit:YgO y ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
destruct(YbKu(dec_clock x)y ev rec tail origin stack credit 98 Nest Chain Et Rt Obs
ltac:(change(spendable y ev+1+YgO y ev rec+98<=spendable(dec_clock x)ev+1+YgO(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia)
(YOs x(dec_clock x)credit eq_refl eq_refl Pot))as(m & Pm & Le);exists m;split;[exact Pm|lia]. }
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez).
pose proof(Yj3(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct(Success z rv Body)as(Rich2 & Res);change(YlF(less98 en ev)(Yl z)ev rec)in Res;rewrite <-Ez in Res.
destruct(YhTg en(Yl y)ev rec Fr Gap Rich2 Res)as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & msg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
+ apply Stay;[refine(conj Obs(conj Len(conj Et(conj Rt _))));change(spendable(Yl y)ev<=spendable en ev);lia|exact Pay].
+ right;left;destruct Meter as(base & c & Mt & _).
assert(c=credit)as ->by(exact(YJn x c credit(proj1 Mt)Pot)).
destruct(proj2(YgtW x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m & Pm & Le) & n0 & Fx & Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- right;right;split;[|split;[exact(YbQS y(YbDO(dec_clock x)y _ _ _ _ Mx Run W Event NC))|exists b0,q,h;exact Event]].
pose proof Event as(p1 & z & exn & P1 & F1 & _ & Body & _).
pose proof(Yj3(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
pose proof(Failure z exn Body)as Put;change(YatV en(Yl u)ev rec)in Put.
assert(End':Yl u=Yl y)by(rewrite End;reflexivity);rewrite End' in Put.
destruct Put as(Obs & Al2 & Et & Rt & Sp).
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
exact(conj Et(conj Rt Obs)).
Qed.
Definition low_YeVw(start:S)lower(Kind:S->S->N->Prop):=
forall head x y,reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->YbL start x ->Y7 x ->Yln x ->
forall credit,Yfv x credit ->
forall j,source_work YI YU(dec_clock x)=Some j ->Kind(dec_clock x)y j ->
forall e,Ysm(dec_clock x)y e ->YSd e ->YSm e=false ->YR0 e=false ->
low_YdlD x y credit.
Theorem low_Ykp0 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YRS[60;59]start lower ->
forall byte,(byte=244 \/byte=250) ->low_YeVw start lower(YwF byte).
Proof.
intros D start U P Warm Core byte Which head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC & pc & b & Byte & Pc & Fetch & NE & NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Loop.
assert(Writer:List.In byte Yfi)by(unfold Yfi;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
refine(low_Yfzb input ctxt s0 k b x y credit j pc D ltac:(destruct Kind as[->| ->];discriminate)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Frame:Yl en=Yl x)by reflexivity.
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(proj2 Al)as Aligned.
pose proof Fetch as Fe.
pose proof(YWq input ctxt s0 k lower byte _ D Writer(Yc3r start lower byte Core Which)
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:Yqc en).
{ exact(YtM(Ybj(Ya2(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yqp bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame AW)
as(child & cur & aa & ak & _ & _ & _ & St & L).
pose proof(proj1 L)as T.
pose proof(Yiw _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:Yaw en ev rec)by(change(Yaw(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(YC2 en fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(YlL input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:Y7 en)by(change(Y7(Yl en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached Yz en(Yh(Yaz(w2n b)))h ->Yl h=Yl en ->
Yawy h(Yaz(w2n b))ev rec).
{ intros h Hit H;exact(Ya7I input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
split.
- refine(Yczo(w2n b)en u _ Kinds Fe Men _ _ Call).
{ intros a z Same(Pos & Res);split;[exact Pos|change(YlF(less98 en ev)(Yl z)ev rec);rewrite Same;exact Res]. }
intros h z r Hit H Body.
exact(YgJP input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned r eq_refl).
- refine(YcmK(w2n b)en u ev rec Kinds Fe Men Fr Gap _ Call).
intros h z r Hit H Body.
exact(YdOM input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned eq_refl).
Qed.
Theorem low_Ykpp input ctxt s0 k lower byte:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
byte<>253 ->List.In byte Yfi ->dispatch_ready byte(Ygmi lower byte)start lower ->
low_YeVw start lower(YwF byte).
Proof.
intros D start NR Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC & pc & b & Byte & Pc & Fetch & NE & NS).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Loop.
refine(low_Yfzb input ctxt s0 k b x y credit j pc D ltac:(rewrite Byte;exact NR)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YWq input ctxt s0 k lower byte _ D Writer Ready
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite <-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem low_Ykqc input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->YAs start lower ->
forall byte,(byte=241 \/byte=242) ->low_YeVw start lower(YwF byte).
Proof.
intros D start U P Warm Sites Paid byte Which.
apply(low_Ykpp input ctxt s0 k lower byte D).
{ destruct Which as[->| ->];discriminate. }
{ unfold Yfi;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap
u' Body' Low' Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same,<-E.
exact(YgKO input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len).
Qed.
Theorem low_Ya2L input ctxt s0 k cut(x y:S)n pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Y7 x ->Yln x ->Yfv x n ->
forall j,source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)) ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->low_YdlD x y n.
Proof.
intros D start(Layout & U & P & Warm & Light & Paid & Made & Clean & Wide & Above & Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
destruct(Ya4q(dec_clock x)y j C Run W)as(e & Event & _ & _).
assert(In:List.In(w2n b)YajN)by(rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[[->| ->]|[->| ->]];auto 40).
assert(N82:w2n b<>82)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(N83:w2n b<>83)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(NR:w2n b<>253)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
pose proof(Ydt7(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(YdSn b In N82 N83 e Kind)as(Need & Push & Imm).
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
- assert(Stay:YatT(dec_clock x)y)by(apply Yb2a;exact(YerE input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm)).
right;right;split;[exact Stay|].
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
destruct e as[q|b0 q|b0 q h].
+ exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event).
+ exfalso;pose proof Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez).
pose proof(Yj3(dec_clock x)p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct Bank as(ev & rec & tail & origin & stack & Live & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Ybev(Ybj(Ya2(dec_clock x))pc)z ev rec b rv In Short Mx Fr(proj1 Live)Body).
+ split;[exact(YbQS y(YbDO(dec_clock x)y _ _ _ _ Mx Run W Event NC))|exists b0,q,h;exact Event].
- assert(Wr:YwF(w2n b)(dec_clock x)y j).
{ split;[exact NC|exists pc,b;split;[reflexivity|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]]. }
destruct Which as[V|Q].
+ exact(low_Ykqc input ctxt s0 k(cut+1)D U P Warm Light Paid _ V head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
+ destruct Light as(_ & _ & _ & _ & _ & _ & Look).
exact(low_Ykp0 input ctxt s0 k(cut+1)D U P Warm Look _ Q head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
Qed.
Theorem low_Ya7S input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Yln x ->Yfv x n ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
List.In(w2n b) [49;63;59;60] ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
(exists m,Yfv y m /\m+100<=n) \/Yag4 x.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
refine(YfBM input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Case':YtJ en b \/Ytl en b)by exact Short.
destruct(Yby5 en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(Ybev en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In |- *;tauto. }
pose proof Light as(_ & _ & _ & _ & _ & _ & Core).
destruct(range_account_debits input ctxt s0 k(cut+1)D U P Warm Core)as(Bal & Hash & Size).
pose proof(range_extcopy_debit input ctxt s0 k(cut+1)D U P Warm Core)as Copy.
cbn[List.In]in In;destruct In as[H|[H|[H|[H|[]]]]].
- refine(Bal head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Hash head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Size head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Copy head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
Theorem low_YbAn input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaAU start cut ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->cut+1<clock y ->
YbL start x ->Yln x ->Yfv x n ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
List.In(w2n b) [93] ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
(exists m,Yfv y m /\m+100<=n) \/Yag4 x.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
destruct(YU2 start x(proj1 M)At)as(head & Top & Past).
refine(YfBM input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(YtJ(dec_clock x)b \/Ytl(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Case':YtJ en b \/Ytl en b)by exact Short.
destruct(Yby5 en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(Ybev en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In |- *;tauto. }
destruct Light as(_ & _ & _ & Tr & _).
refine(QdeF.range_transient_drop input ctxt s0 k(cut+1)D Tr head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
Theorem low_load_round input ctxt s0 k(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 x ->reached QG.entry_call start Ycc x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->
YbL start x ->Yln x ->Yfv x n ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
w2n b=92 ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
(exists m,Yfv y m /\m+100<=n) \/Yag4 x.
Proof.
intros D start Ax Loop On Run Bank Meter Pot W NC Byte Pc Fetch.
exact(YfBM input ctxt s0 k b x y n j pc D ltac:(rewrite Byte;discriminate)Pc Fetch Bank Meter Loop On Run Pot W NC
(QcQI.YjvV input ctxt s0 k x y pc b D Ax Byte Fetch)).
Qed.
Theorem failed input ctxt s0 k(x y:S)credit j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycc x ->YbL start x ->Yln x ->Yfv x credit ->
evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
w2n b<>253 ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
YatT(dec_clock x)y ->((exists b0 q h,Ysm(dec_clock x)y(opcode_failed b0 q h)) \/
(w2n b=255 /\KillDebit.in_rounds start /\Yal Yap x=true)) ->
(exists m,Yfv y m /\m+100<=credit) \/Yag4 x.
Proof.
intros D start Loop Bank Meter Pot Run W NC NR Pc Fetch Stayed Reason.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:YhM x ev rec).
{ refine(YvK x x ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
destruct(N.lt_ge_cases(spendable x ev)100)as[Poor|Rich].
{ right;exists ev,rec;split;[exact Aligned|split;[exact Fr|split;[exact Gap|exact Poor]]]. }
left;destruct(Stayed ev rec Live Fr Gap)as(Et & Rt & Obs).
destruct(YHh(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Em:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+100<=spendable(dec_clock x)ev).
{ assert(A:forall b0 q h,Ysm(dec_clock x)y(opcode_failed b0 q h) ->spendable y ev+100<=spendable(dec_clock x)ev).
{ intros b0 q h Event;destruct(YbXV(dec_clock x)y(opcode_failed b0 q h)j ev rec Mx Em Fr Gap Et Rt Run W Event NC)as[Keep0|Burn].
- exfalso;destruct Event as(p1 & z & ex & P1 & F1 & _);destruct Keep0 as(p2 & u2 & P0 & Raise).
rewrite P1 in P0;injection P0 as <-;pose proof(YbX1(Ybj(Ya2(dec_clock x))p1)_ b0(proj1 Mx)Raise)as Revert.
pose proof(Yj3(dec_clock x)p1 pc b0 b P1 Pc F1 Fetch)as Same;lia.
- rewrite Burn;exact Rich. }
destruct Reason as[(b0 & q & h & Ev0)|(Byte & Deb & On)];[exact(A _ _ _ Ev0)|].
destruct(Ya4q(dec_clock x)y j(proj1 Mx)Run W)as(e & Event & _ & _).
destruct e as[q|b0 q|b0 q h];[exfalso;apply NC;exact(YDe(dec_clock x)y j q(proj1 Mx)Run W Event)| |exact(A _ _ _ Event)].
destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez);pose proof(Yj3(dec_clock x)p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlC YU _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & byte & j' & P0 & _ & Call & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Route:YfR(w2w b:word 64)dispatcher=Some(YYC 255,Some(YkV(strlit "op_selfdestruct")))).
{ unfold w2w;rewrite Byte;vm_cast_no_check(eq_refl(Some(YYC 255,Some(YkV(strlit "op_selfdestruct"))))). }
assert(Fn:FLOOKUP Yi(strlit "op_selfdestruct")=Some([],(Yh guestFn_op_selfdestruct,One)))by(match goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
change(spendable(Yl y)ev+100<=spendable en ev);rewrite Ez.
refine(YcZk en z _ _ _ rv ev(ex_intro _ _ Route)Fn Mx _ Body);intros v last Handler.
exact(Deb _ Iter _ (YTs _ _ en u _ _ _(ex_intro _ _ Route)Fn Site Fetch Mx Call)ev v last E Handler). }
assert(Bit:YgO y ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
refine(YbKu(dec_clock x)y ev rec tail origin stack credit 100 Nest(conj E(conj R(Qkv.Yim x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YOs x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+YgO y ev rec+100<=spendable(dec_clock x)ev+1+YgO(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.

End PoorCallFix.

Module RoundFix.
Import Basic Qau.
Import lemmas asm extra finite_map.
Import alist alignment option SourceAllocation list rich_list QCJ.
Import QaK Qbj Qak Qaj QQ Qex.
Import Qk8 Lia.
Import ffi pan_commonProps List Base Classical words string mlstring panLang panSem panProps Ast HostMemory GasLimit.
Import Submission Challenge NatE Observations SourceSemantics SubmissionModel QG.
Import QN Q20 Q3y QkS Qay QaH QJ.
Import Qca Qa1 Qdi Q3E Qa5 QEj Q3H QPT QcL Qyh QsD Q0k.
Import Qaw Qbh Q3Y Q6a QiJ Qh4.
Import Q5y Q7z QIA QKe QIA QKe ListNotations QDV QaZt QSU.
Import QbBC Qbyh Qbbr Qbor QbMj Qbos Qbd5.
Open Scope N_scope.
Local Opaque FocusFix.call_price PoorFix.cost StorageEnd.storage_cheap evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Definition S:=state 64 HostMemory.HostMemory.
Definition focused_split root(start:S)rate middle:=forall s t k b j,reached root start YU s ->mapped s ->has_heap s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->~YbM s t k ->List.In(w2n b)focal_bytes ->YAM s t b j ->k+rate*room t<=458*middle+rate*room s /\ (~pairing_call(w2n b)s -> k+rate*room t<=middle+rate*room s /\ (List.In(w2n b) [241;242;244;250] -> k+rate*room t<=FocusFix.call_price+rate*room s)).
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yam1(set_clock(k+3)s0)1 ->Y6H QG.entry_call start ->KillDebit.in_rounds(set_clock(k+3)s0) ->
cheap<=dear ->five<=dear*5 ->N.max(N.max(cheap*3)(6*five))(139+PoorFix.cost)<=last ->N.max(cheap*3) (6*five)<=middle ->N.max middle(N.max cheap FocusFix.call_price+deposit)<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
hash_split QG.entry_call start rate cheap ->dual_split QG.entry_call start rate five ->self_shallow QG.entry_call start rate five ->139+StorageEnd.storage_cheap<=last ->139+YUn<=cheap ->
focused_split QG.entry_call start rate middle ->
(forall s t j,reached QG.entry_call start YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->YbM s t j ->j+rate*room t<=clean+rate*room s) ->
whole_split QG.entry_call start rate high ->
Qbvs.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Debit Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8(Move & Split)Hash30 Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).

destruct Open as(c' & l & bal & Pot' & Fs & Status & ->);pose proof(YJn s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite <-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,Yfv t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal /\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,Yfv t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal /\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Stops:forall Q,frames t l ->bal=last ->cold t ->Q<=last ->j+rate*room t<=Q+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal /\j+rate*room t<=h+rate*room s).
{ intros Q Fq Eb Cold B W';exists(dear*m+deposit*N.of_nat l+0),Q;pose proof(Loss m 0 ltac:(lia)).
split;[exists m,l,0;auto 7|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YU(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YagI 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YagH).
assert(Run':evaluate(YU,dec_clock x)=(None,y))by(rewrite Dx;apply YMp;[exact Run|discriminate]).
assert(On:Yal Yap x=true)by(apply YTv;[exact Act|lia]).
assert(On':Yal Yap y=true)by(apply YTv;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Ycc x)by(rewrite Up;exact(YadX 3 _ _ _ _ At)).
destruct(YU2 _ _(proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
assert(Ty:1<clock y)by(change(1<clock t+3);lia).
destruct(Above top Top y(QbE.prefix_next _ _ _ Pre On Run')On' Ty)as(_ & By).
assert(Shallow:~deep t)by exact(next_stack _ y By).
pose proof(YaBk _ _ Prem)as Drops.
assert(Arena:Y7 x).
{ destruct Drops as(_ & U & P & _).
exact(YlZ(set_clock(k+3)s0)x Ycc(1+1)Mu(Qau.Yad _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
destruct(Split _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
assert(Fx:frames x l)by exact(YQw s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQw y t i eq_refl eq_refl)).
destruct(YaQ YI YU(dec_clock x))as(j2 & W2).
destruct(classic(YbM(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YaU5 input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(YDm x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YaQD 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbM(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YaYy 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_ & C)];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(YHh _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgO s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YKL;exact Pc|].
rewrite Dx;change(Ybj(Ya2(more 3(dec_clock s)))pc)with(more 3(Ybj(Ya2(dec_clock s))pc));rewrite YKL;exact Fetch. }
pose proof(YaYi input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal /\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- refine(Stays m 1 cheap Pm(Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(YDm x _ _ Fx Fa)as <-.
refine(Opens m2 98 cheap(Ylt 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)whole_bytes ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter M Heap Run W NC Wb Op). }
assert(Which:(w2n b=94 \/w2n b=55 \/w2n b=57 \/w2n b=62) \/w2n b=92 \/w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
destruct(classic(pairing_call(w2n b) (dec_clock s)))as[(Call & Check)|Dry].
{ destruct(Qde8.YfCn input ctxt s0 k 1 s t c pc b D Tick Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Call Pc2 Fetch2 Check)as(m3 & l' & Fa & Fb & Pm3 & Deep).
pose proof(YDm x _ _ Fx Fa)as <-.
refine(Opens m3 44998(458*middle) (Ylt 3 t m3 Pm3) (Back _ Fb)Funded Deep _ _).
- lia.
- exact(proj1(Medium _ _ _ b i Iter M Heap Run W NC ltac:(unfold focal_bytes;cbn[List.In];lia)Op)). }
assert(Mid:List.In(w2n b)[241;242;244;250;255;49;63;59;60;71;93;92] -> j+rate*room t<=middle+rate*room s).
{ intro Wb;exact(proj1(proj2(Medium _ _ _ b i Iter M Heap Run W NC Wb Op)Dry)). }
assert(ShortEnd:List.In(w2n b)[255;92;93;49;63;59;60;241;242;244;250] ->
 Yag4 x ->j+rate*room t<=last+rate*room s).
{ intros Ib Poor.
assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(PoorFix.early input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Ib Pc Fetch I Poor')as Low;lia. }
destruct Which as[Read|[Read|[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]]]].
- clear Mid.
assert(Self:j+rate*room t<=cheap*3+rate*room s).
{ destruct(Move _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
assert(Mid:j+rate*room t<=middle+rate*room s)by lia.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(Qcz0.YdhC input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 3(cheap*3) (Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Self);lia.
* refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _) _);lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(QcQI.load_round input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 100 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
* destruct(PoorCallFix.low_load_round input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Poor].
-- refine(Stays m3 100 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
-- refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _)(ShortEnd _ Poor));cbn[List.In]in Read|-*;lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- clear Mid.
assert(Self:j+rate*room t<=6*five+rate*room s).
{ destruct(Hash30 _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
unfold QbVG.Yb0h in I2;cbn[List.In]in I2;lia. }
assert(Mid:j+rate*room t<=middle+rate*room s)by lia.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(Qcz1.YeDc input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 30(6*five) (Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Self);lia.
* refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _) _);lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W Shallow)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(Yj3(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(YbyO input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 5 five(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Self);lia.
* refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _) _);lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(YbAn input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
* destruct(PoorCallFix.low_YbAn input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Poor].
-- refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
-- refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _)(ShortEnd _ Poor));cbn[List.In]in Read|-*;lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(Ya7S input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
* destruct(PoorCallFix.low_Ya7S input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Poor].
-- refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
-- refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _)(ShortEnd _ Poor));cbn[List.In]in Read|-*;lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(Ya9Z(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(PoorCallFix.failed input ctxt s0(k+3)x y c j2 pc b D Rise Bank Meter(Yqu 3 s c Pot)Run' W2 NC2
 ltac:(lia) Pc2 Fetch2 Stay(or_intror(conj Kill(conj Debit On))))as[(m3 & Pm3 & Deep)|Poor].
* refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
* refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _)(ShortEnd _ Poor));cbn[List.In];lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yuu in Mem;cbn[List.In]in Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In]in In2|-*;tauto).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ pose proof(Back _(Yjm _ x y l Bank Stay Fx))as Kept.
destruct(Qcom.Ydbf input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 In2 Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* refine(Stays m3 98 high(Ylt 3 t m3 Pm3)Kept Funded _ _(Whole Wb));lia.
* destruct(YhcB input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yqu 3 s c Pot)W2 NC2 In2 Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Poor].
-- refine(Stays m3 98 high(Ylt 3 t m3 Pm3)Kept Funded _ _(Whole Wb));lia.
-- assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(StorageEnd.poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In2 Pc Fetch I Poor')as Small.
refine(Stops(139+StorageEnd.storage_cheap)Kept Funded Off Cs _);lia.
+ exfalso;pose proof(Yj3(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yuu in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(YaUj input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ refine(Stays m3 98 high(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+ pose proof(YDm x _ _ Fx Fa)as <-.
refine(Opens m3 196 high(Ylt 3 t m3 Pm3) (Back _ Fb)Funded _ _(Whole Wb));lia.
+ apply Cheap.
assert(Poor':Yag4(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(YvK x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YaX8 input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(PoorCallFix.low_Ya2L input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(Yqu 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off & Failure)]].
+ refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+ pose proof(YDm x _ _ Fx Fa)as <-.
assert(O:j+rate*room t<=FocusFix.call_price+rate*room s).
{ apply(proj2(proj2(Medium _ _ _ b i Iter M Heap Run W NC ltac:(unfold focal_bytes;cbn[List.In];lia)Op)Dry));cbn[List.In];lia. }
refine(Opens m3 98 FocusFix.call_price(Ylt 3 t m3 Pm3) (Back _ Fb)Funded _ _ O);lia.
+ destruct(PoorCallFix.failed input ctxt s0(k+3)x y c j2 pc b D Rise Bank Meter(Yqu 3 s c Pot)Run' W2 NC2
 ltac:(destruct Which as[[H|H]|[H|H]];lia) Pc2 Fetch2 Stay(or_introl Failure))as[(m3 & Pm3 & Deep)|Poor].
* refine(Stays m3 98 middle(Ylt 3 t m3 Pm3) (Back _(Yjm _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
* refine(Stops last(Back _(Yjm _ x y l Bank Stay Fx))Funded Off(N.le_refl _)(ShortEnd _ Poor));cbn[List.In];lia.
Qed.
End RoundFix.

Module OpenFix.
Import Basic.
Import Qjw lemmas asm extra finite_map alist alignment option SourceAllocation list rich_list QT.
Import Qex Lia ffi pan_commonProps List Base Classical.
Import words string mlstring panLang panSem panProps Ast HostMemory GasLimit Submission Challenge NatE Observations.
Import SourceSemantics SubmissionModel QG QN QJ.
Import Qa1 Qgi Qgl QhM QkJ Qbh.
Import QnC Q5y QKe QKe ListNotations QDV.
Import QnC Qbbr Q4f Qbos Qbvs Qbd5.
Open Scope N_scope.
Local Opaque FocusFix.call_price PoorFix.cost StorageEnd.storage_cheap evaluate Yi guestAst panSem.evaluate evaluate_decls.
Theorem YjRs five rate cheap dear deposit last terminal middle high clean:
cheap<=dear ->five<=dear*5 ->N.max(N.max(cheap*3)(6*five))(139+PoorFix.cost)<=last ->N.max(cheap*3) (6*five)<=middle ->N.max middle(N.max cheap FocusFix.call_price+deposit)<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>RoundFix.focused_split QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+StorageEnd.storage_cheap<=last ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>Qbd5.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qbd5.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qbd5.hash_split QG.entry_call(set_clock k s0)rate cheap) ->YGj rate YU terminal ->
covered_starts(fun _ _ s0 k=>Qbd5.whole_split QG.entry_call(set_clock k s0)rate high) ->
YGj rate(Yh guestFn_run_frames) (YavI terminal YBY(dear*(YBY+98)+last)).
Proof.
intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _(YaI _ _ Split(YaI _ _ Hash Old)) (YaI _ _ Med(YaI _ _ Cl KillDebit.raised_rounds))))(YaI _ _(YaI _ _(YaI _ _ Dear Done)Yc7c)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & (Rounds & HashRows & OldRows) & Medium & Clean & Debit) & ((Row & Fin) & Fund) & Facts & Late & Meter & _).
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
refine(YcQM _ _(money dear deposit last)terminal rate _ _
Row _ _ _ _).
- intros s t n R;exact(Pay s t n R).
- intros s u n p j R;refine(RoundFix.priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last D Prem Pay Debit Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j R).
+ intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+ exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund h At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
pose proof(YJn h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite <-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YBY+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End OpenFix.

Module NormalFix.
Import Basic Qam.
Import lemmas asm extra finite_map alist alignment option SourceAllocation list rich_list.
Import QT QQ Qex Lia ffi pan_commonProps.
Import List Base Classical words string mlstring panLang panSem panProps Ast HostMemory GasLimit Submission.
Import Challenge NatE Observations SourceSemantics SubmissionModel QG Qaa QN.
Import QJ Qa1 Qgi Qgl QhM QkJ.
Import Qbh Qh4 QKe QKe ListNotations.
Import QDV QaaH Qam Q70 Qbbr Q4f Qbos Qbvs Qbd5 QdYi Qb0 Qa8.
Open Scope N_scope.
Local Opaque FocusFix.call_price PoorFix.cost StorageEnd.storage_cheap evaluate Yi guestAst panSem.evaluate evaluate_decls.
Theorem Yjvk five rate cheap dear deposit last terminal middle high clean:
cheap<=dear ->five<=dear*5 ->N.max(N.max(cheap*3)(6*five))(139+PoorFix.cost)<=last ->N.max(cheap*3) (6*five)<=middle ->N.max middle(N.max cheap FocusFix.call_price+deposit)<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>RoundFix.focused_split QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+StorageEnd.storage_cheap<=last ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>Qbd5.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qbd5.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qbd5.hash_split QG.entry_call(set_clock k s0)rate cheap) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU terminal) ->
covered_starts(fun _ _ s0 k=>Qbd5.whole_split QG.entry_call(set_clock k s0)rate high) ->
covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Yd1 row ->
evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->
Ych rate Yar sys(Yh guestFn_run_frames) (YavI terminal YBu(dear*(YBu+98)+last))).
Proof.
intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _(YaI _ _ Split(YaI _ _ Hash Old)) (YaI _ _ Med(YaI _ _ Cl KillDebit.raised_rounds))))(YaI _ _(YaI _ _(YaI _ _ Dear Done)YbaF)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & (Rounds & HashRows & OldRows) & Medium & Clean & Debit) & ((Row & Fin) & Fund) & Facts & Late & Meter & _)row fin sys Root Run0 Site.
pose proof(Yn _ _ _ _ _ _ Root Site)as Top.
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(Map0 & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
assert(OnRow:Ych rate Yar sys YU terminal).
{ intros a R Ma Ha.
destruct(Yjvw row fin a(eq_trans(YlG _ _ _ _ Root)(proj1 Map0))Run0(Yn _ _ _ _ _ _ Site R))as(y & Y).
exact(Row a y(Yn _ _ _ _ _ _ Top R)Y Ma Ha). }
refine(YcQM _ _(money dear deposit last)terminal rate _ _
OnRow _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(RoundFix.priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last D Prem Pay Debit Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+ intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+ exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
pose proof(YJn h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite <-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YBu+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End NormalFix.

Module FocusRoundFix.
Import string mlstring panLang ffi Submission QTl lemmas asm.
Import Q9J Qaa8 Q0Z panSem panProps extra.
Import Classical words.
Import QVi Basic.
Import finite_map alist alignment option SourceAllocation list rich_list.
Import Qex QTe pan_commonProps Ast HostMemory GasLimit Challenge NatE Observations.
Import SourceSemantics SubmissionModel QG Q0k.
Import QB9 QJv QKE QLq QaaI Qael Q1d Qauy Qauf.
Import Base Lia List Qyy QUx.
Import QaH QN.
Import QT QJ QuR Qgi Qgl.
Import Qt9 Qts Qnj Qa1 Q3g Q1e QcQV QDW Qazz.
Import QNZ QaHd ListNotations Qbi3 Qbmz QbIC Qde6 QdUK QbQ1 LiveTable ReadRowsFix.
Import SlabFix SetsFix SlabRowsFix OpenRowsFix FocusFix CallRoundFix DryRoundFix.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yeg low_opcodes.
Section TestPremises.
Hypothesis Sm:YyE YU(Yh guestFn_destroy_storage)Yqd.
Hypothesis Given:Ys9 Yi8.
Theorem split_given:covered_starts(fun _ _ s0 k=>RoundFix.focused_split QG.entry_call(set_clock k s0)lean_rate dry_price).
Proof.
refine(Yb9 _ _ _(YaI _ _(low_quick_given Sm Given) (YaI _ _(YaI _ _(YaI _ _ Given Qbhk.done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _(KillRoundFix.YfPk Sm Given) (YaI _ _(calls_in_rounds Sm Given) (Yiyz Sm Given))))))).
intros input ctxt s0 k(Old & (((G & Pair) & Site & _) & E & Kill & Calls & Test))s t j b i At M Heap Run W NC Seen Op.
pose proof(more_from s(G s At) (Site s At))as Gm.
split.
- pose proof(Old _ _ _ b i At M Heap Run W NC Seen Op)as X.
assert(OldPrice:low_quick_price<=458*dry_price)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
lia.
- intro NotPair.
pose proof(List.Forall_cons _(List.Forall_inv(Kill s t At Run)) (Calls s t At Run))as Other.
destruct(classic(QaPG.checked YU(Q0k.more 3 s)))as[Checked|Dry].
+ assert(OtherTag:List.In(w2n b)(tags NoCall)).
{ unfold tags;unfold Qbd5.focal_bytes in Seen.
assert(Noncalling:~((w2n b=241 \/ w2n b=242) \/ (w2n b=244 \/ w2n b=250)))by(intro Ca;exact(NotPair(conj Ca Checked))).
cbn[List.In]in Seen|-*;lia. }
split;[|intro X;unfold tags in OtherTag;cbn[List.In]in OtherTag,X;lia].
refine(N.le_trans _ _ _(dry_opcodes NoCall YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Other s t j(reached_root _ _)M Heap Run W NC b i OtherTag Op) (proj1(N.add_le_mono_r _ _ _)other_limit)).
+ split.
* refine(N.le_trans _ _ _(dry_opcodes DryPath YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run Dry)Other))s t j(reached_root _ _)M Heap Run W NC b i Seen Op) (proj1(N.add_le_mono_r _ _ _)dry_limit)).
* intro Cb;pose proof(dry_opcodes DryCall YU s Gm(OpcodeFix.pre_entry _ _ _(PreFix.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run Dry)Other))s t j(reached_root _ _)M Heap Run W NC b i Cb Op)as T.
exact T.
Qed.
End TestPremises.
End FocusRoundFix.

Module CasesFix.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QG QN QJ.
Import Qgi Qgl.

Open Scope N_scope.
Import QJ QuR Qt9 Qnj.
Import Qts QB9 words Q4e Qgi Qgl.
Import QMo QNZ.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Import ListNotations OpcodeFix.
Local Opaque evaluate Yi Qts.walk Q1e.lwalk.
Definition self_cost:=SelfArmFix.YbPz.
Definition focus_cost:=FocusFix.dry_price.
Definition whole_cost:=WholeFix.whole_price.
Lemma whole:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>Qbd5.whole_split QG.entry_call(set_clock k s0)lean_rate whole_cost).
Proof. exact(WholeFix.whole_given YIk). Qed.
Lemma focused n:focus_cost<=n ->Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>
 RoundFix.focused_split QG.entry_call(set_clock k s0)lean_rate n).
Proof.
intros L G;unfold focus_cost in L;refine(Yb9 _ _ _(FocusRoundFix.split_given YIk G)).
intros input ctxt s0 k Pay s t j b i At M H E W NC InB Op.
destruct(Pay s t j b i At M H E W NC InB Op)as[Pair Other].
change LiveTable.lean_rate with OpcodeFix.lean_rate in *.
split;[lia|intro Np;destruct(Other Np)as[Bound Call];split;[lia|exact Call]].
Qed.
Lemma self_bound n:self_cost<=n ->Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>
 Qbd5.self_shallow QG.entry_call(set_clock k s0)lean_rate n).
Proof.
intros L G;unfold self_cost in L;refine(Yb9 _ _ _(SelfRoundFix.Yg3P YIk G)).
intros input ctxt s0 k Pay s t j At M H E W Nd.
change LiveTable.lean_rate with OpcodeFix.lean_rate in *.
destruct(Pay s t j At M H E W Nd)as[Down [Bound|Rest]];split;auto;left;lia.
Qed.
End CasesFix.

Module FramesFix.
Import Basic Qam.
Import Qjw lemmas asm extra finite_map alist alignment option SourceAllocation list.
Import rich_list QT.
Import QQ Lia ffi pan_commonProps List Base Classical words.
Import string mlstring panLang panSem panProps Ast HostMemory GasLimit Submission Challenge NatE Observations SourceSemantics.
Import SubmissionModel QG QN QJ.
Import Qa1 QmQ Qgi Qgl Qt9.
Import Qh4 QnC Q5y QB9 QKe.
Open Scope N_scope.
Import ListNotations QDV QJv QKE Q0K QaaH Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QnC QMo QaaI Qaek QNZ Qaug Qbvs.
Definition R_exec:=OpcodeFix.lean_rate.
Definition small_round:=Eval vm_compute in N.max(139+QDV.YUn)(N.max OpcodeFix.push_price((OpcodeFix.Ybzg+2)/3)).
Definition five_fee:=Eval vm_compute in N.max CasesFix.self_cost((OpcodeFix.YbUY+5)/6).
Definition middle:=Eval vm_compute in N.max CasesFix.focus_cost(N.max(small_round*3)(6*five_fee)).
Definition last_round:=Eval vm_compute in N.max
 (N.max(N.max(small_round*3)(6*five_fee))(139+PoorFix.cost))(139+StorageEnd.storage_cheap).
Definition frame_deposit:=Eval vm_compute in ExitFix.clean+last_round.
Definition unit_fee:=Eval vm_compute in N.max(N.max small_round((five_fee+4)/5))
(N.max((N.max middle(N.max small_round FocusFix.call_price+frame_deposit)+97)/98)
 (N.max((CasesFix.whole_cost+97)/98)((CasesFix.whole_cost+frame_deposit+195)/196))).
(* Operand quotes, focus prices, cleanup, and final maxima. The fourth entry is optional. *)
Definition components:=Eval vm_compute in
 (snd(snd StorageFix.YbJC),snd(snd StorageFix.YbJB),CreateFix.create_fee,
 (let T:=Qade.op_rows LiveTable.more_extras in let X:=Qade.op_loops in
 Qts.Ydb(ChildFix.children T X (LiveTable.few_paid T X))(strlit "op_create2")[]),
 FocusFix.dry_price,FocusFix.call_price,ExitFix.clean,small_round,last_round,middle,CasesFix.whole_cost,unit_fee).
Local Opaque LiveTable.few_paid LiveTable.more_extras ChildFix.children Qade.op_rows Qade.op_loops FocusFix.cost.
Lemma expanded:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>Qbd5.hash_split QG.entry_call(set_clock k s0)R_exec small_round).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _
(CopyFix.Yg84 G)
(PushFix.cheap_rounds G))).
intros input ctxt s0 k(Rows & Quick);unfold R_exec;split.
2:{ assert(Q:OpcodeFix.push_price<=small_round)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:OpcodeFix.Ybzg<=small_round*3)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Lemma hashed:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>Qbd5.dual_split QG.entry_call(set_clock k s0)R_exec five_fee).
Proof.
intro G;refine(Yb9 _ _ _(CopyFix.Yi0O G)).
assert(Le:OpcodeFix.YbUY<=6*five_fee)by(apply N.leb_le;vm_cast_no_check(eq_refl true)).
intros input ctxt s0 k Rows;unfold R_exec.
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Import Qb0 Qjw.
Definition open_frames_total:=Eval vm_compute in YavI ExitFix.revert_exit YBY(unit_fee*(YBY+98)+last_round).
Definition joint_frames_total:=Eval vm_compute in YavI CleanupFix.YcNn YBu(unit_fee*(YBu+98)+last_round).
Lemma normal_exit:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
 evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga R_exec s YU CleanupFix.YcNn).
Proof.
intro G;exact(CleanupFix.Yilf YIk G).
Qed.
Theorem open_frames_hold:Yjj YDV YDg ->YJF ->YGj R_exec(Yh guestFn_run_frames)open_frames_total.
Proof.
intros A C;pose proof(Ybki(Y9T YU _ _ A)C)as G.
assert(Price:YavI ExitFix.revert_exit YBY(unit_fee*(YBY+98)+last_round)=open_frames_total)by(vm_cast_no_check(eq_refl open_frames_total)).
rewrite <-Price.
refine(OpenFix.YjRs five_fee R_exec small_round unit_fee frame_deposit last_round ExitFix.revert_exit middle CasesFix.whole_cost ExitFix.clean
 _ _ _ _ _ _ _ _ (CasesFix.focused _ _ G) (ExitFix.cleanup YIk G) _ _ (CasesFix.self_bound _ _ G)
 (hashed G) (expanded G) (ExitFix.revert_dear YIk G) (CasesFix.whole G));apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Theorem joint_frames_hold:Yjj YDV YDg ->YJF ->
 covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Yd1 row ->
 evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->
 Ych R_exec Yar sys(Yh guestFn_run_frames)joint_frames_total).
Proof.
intros A C;pose proof(Ybki(Y9T YU _ _ A)C)as G.
assert(Price:YavI CleanupFix.YcNn YBu(unit_fee*(YBu+98)+last_round)=joint_frames_total)by(vm_cast_no_check(eq_refl joint_frames_total)).
rewrite <-Price.
refine(NormalFix.Yjvk five_fee R_exec small_round unit_fee frame_deposit last_round CleanupFix.YcNn middle CasesFix.whole_cost ExitFix.clean
 _ _ _ _ _ _ _ _ (CasesFix.focused _ _ G) (ExitFix.cleanup YIk G) _ _ (CasesFix.self_bound _ _ G)
 (hashed G) (expanded G) (normal_exit G) (CasesFix.whole G));apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
End FramesFix.
Open Scope N_scope.
Local Opaque FramesFix.components.

Module SeedFix.
Import words alignment lemmas extra asm.
Import QaH Base Classical string finite_map mlstring.
Import panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations Ast GasLimit HostMemory Submission QN.
Import QT QG Qh4 QnC QaPE.
Import QaT8 Qt9 QuR Q5y Qgi QmQ QJ QQE Qau6 Qgl QJv.
Import QKE.
Open Scope N_scope.
Import Q0K QuR QNZ Qt9 Qb0M QbcM SignerFix FramesFix.
Local Opaque evaluate Yi guestAst source_work.
Definition Yc6l:=QdVu.Yc6l.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",FramesFix.open_frames_total);(strlit "set_delegation",SignerFix.signer_flat)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 Yc6l)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yh7 Yc6l)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ycg root start)Yc6l ->Ych lean_rate root start(Yh guestFn_run_frames)FramesFix.open_frames_total ->
Ych lean_rate root start(Yh guestFn_set_delegation)SignerFix.signer_flat ->Yfq lean_rate root start(Ydb low_rows).
Proof.
intros G R D;refine(Ybkn lean_rate root start[] (Yh7 Yc6l)chain_names(YIu root start Yc6l G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YLy lean_rate root start[(strlit "set_delegation",SignerFix.signer_flat)]_ _ _ _);[refine(YLy lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Ybqk as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjj YDV YDg ->YJF ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall(Ycg QG.entry_call start)YoU /\forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Yfq lean_rate(Yh guestFn_process_unchecked_system_transaction)sys(Ydb low_rows)).
Proof.
intros A C;pose proof(FramesFix.open_frames_hold A C)as R.
pose proof(SignerFix.signer_delegation(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Yb9 _ _ _(YaI _ _(Ydi1 A C)(YaI _ _ R(YaI _ _ D(YaI _ _ Qbvw.state_restore_covered QdVs.YjDg))))).
intros input ctxt s0 k(G & Hr & Hd & Undo & Cheap);cbv zeta;pose proof(YdGF _ _ G)as L;split;[exact L|].
intros sys Rx;refine(low_rows_ok _ _ _(Qws.YoE _ _ _ _ _ _ _ Rx Hr) (Qws.YoE _ _ _ _ _ _ _ Rx Hd)).
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(QaSb.YaMC _ _ _ _ Rx _ _ Undo));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|].
apply QbQ8.YdTh;[exact(Cheap sys Rx)|].
refine(List.Forall_impl _ _ L);intros a;exact(QaSb.YaHA _ _ _ _ Rx a).
Qed.
End SeedFix.

Module DelFix.
Import Base Classical words finite_map alist string mlstring panLang panSem panProps asm Ast HostMemory.
Import alignment lemmas extra Lia ffi list SourceSemantics SubmissionModel NatE Challenge Observations GasLimit Submission Relations option ZArith SourceAllocation pan_commonProps Classical_Prop FunctionalExtensionality PropExtensionality rich_list List.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau Qay QaH Qtt Qaf Qao Qaw QhL.
Import Qb0s QbkA Qb6G Qa1w QbsO Q0K.
Import Qt9 QmQ QjV Qgi Qgl QhM QkJ Qqf QnC QaVJ QbB QpJ Qbd QaP QaU Qch Qbi QU QaPE QaT8 QiJ QdG Qts Qh4 QzC QvI Qab.
Import QcnV Qczr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsW Qad0.
Import QdXr QdXs QdgV Q0Z QaBO QuR Qml QLl Qbyc.
Import ListNotations.
Definition YrH:N:=FramesFix.R_exec.
Definition ws_opt_cost:N:=Eval vm_compute in match snd(fst(fst ReadFix.components)) with Some n=>n|None=>0 end.
Lemma ws_opt_ok:Qdn.YaZ ReadFix.root_map (strlit "ws_get_account_optional")=Some ws_opt_cost.
Proof. vm_cast_no_check(eq_refl(Some ws_opt_cost)). Qed.
Lemma ws_opt_row {F} root(start:state 64 F):Ycg root start(strlit "ws_get_account_optional",ws_opt_cost).
Proof.
intros ps body sh D.
exact(ReadFix.map_ok root start(strlit "ws_get_account_optional")ps body sh ws_opt_cost D ws_opt_ok).
Qed.
Lemma set_row {F} root(start:state 64 F):Ycg root start(strlit "htab_set",Qbyc.YbPQ).
Proof.
refine(YhB root start "htab_set" (Yh guestFn_htab_set) Qbyc.YbPQ _ (Yfu _ _ _ _ (@Qbyc.YbyW F))).
vm_cast_no_check(eq_refl(Some(Yh guestFn_htab_set))).
Qed.
Local Abbreviation PreOpt:=(Yh guestFn_get_pre_state_account_optional).
Local Abbreviation AccOpt:=(Yh guestFn_get_account_optional).
Local Abbreviation GetAcc:=(Yh guestFn_get_account).
Local Abbreviation Erase:=(Yh guestFn_clear_account_preserving_balance).
Local Abbreviation Commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation Destroy:=(Yh guestFn_destroy_account).
Definition e0:=((strlit "ws_get_account_optional",ws_opt_cost)::((strlit "htab_set",Qbyc.YbPQ)::YoU)).
Definition p_pre:N:=Eval vm_compute in match Yl0(Yh7 e0)2 PreOpt with Some n=>n|None=>0 end.
Definition e1:=((strlit "get_pre_state_account_optional",p_pre)::e0).
Definition p_acc:N:=Eval vm_compute in match Yl0(Yh7 e1)2 AccOpt with Some n=>n|None=>0 end.
Definition e2:=((strlit "get_account_optional",p_acc)::e1).
Definition p_get:N:=Eval vm_compute in match Yl0(Yh7 e2)2 GetAcc with Some n=>n|None=>0 end.
Definition e3:=((strlit "get_account",p_get)::e2).
Definition ds_fix:=((strlit "destroy_storage",Yqd)::e3).
Definition dp_fix:N:=Eval vm_compute in match Yl0(Yh7 ds_fix)2 Destroy with Some n=>n|None=>0 end.
Definition ads_fix:=((strlit "destroy_account",dp_fix)::ds_fix).
Definition cp_fix:N:=Eval vm_compute in match Yl0(Yh7 ads_fix)2 Commit with Some n=>n|None=>0 end.
Definition cs_fix:=((strlit "modify_state_commit",cp_fix)::ads_fix).
Definition ep_fix:N:=Eval vm_compute in match Yl0(Yh7 cs_fix)2 Erase with Some n=>n|None=>0 end.
Definition es_fix:=((strlit "clear_account_preserving_balance",ep_fix)::e3).
Definition live_row_fix:N:=Eval vm_compute in match YKK[] (Yh7 es_fix)deletion_row with Some n=>n|None=>0 end.
Lemma Yjvy_fix {F} root(start:state 64 F):
List.Forall(Ycg root start)YoU ->
(forall e,reached root start Erase e ->cheap_destroys Erase e) ->
Ycj root start deletion_row live_row_fix.
Proof.
intros L A.
assert(L0:List.Forall(Ycg root start)e0)by(constructor;[apply ws_opt_row|constructor;[apply set_row|exact L]]).
assert(L1:List.Forall(Ycg root start)e1).
{ constructor;[|exact L0]. refine(YhB _ _ "get_pre_state_account_optional" PreOpt p_pre _ _).
- vm_cast_no_check(eq_refl(Some PreOpt)).
- refine(YQU _ _ _ 2(YIu _ _ _ L0)_ _ _);vm_cast_no_check(eq_refl(Some p_pre)). }
assert(L2:List.Forall(Ycg root start)e2).
{ constructor;[|exact L1]. refine(YhB _ _ "get_account_optional" AccOpt p_acc _ _).
- vm_cast_no_check(eq_refl(Some AccOpt)).
- refine(YQU _ _ _ 2(YIu _ _ _ L1)_ _ _);vm_cast_no_check(eq_refl(Some p_acc)). }
assert(L3:List.Forall(Ycg root start)e3).
{ constructor;[|exact L2]. refine(YhB _ _ "get_account" GetAcc p_get _ _).
- vm_cast_no_check(eq_refl(Some GetAcc)).
- refine(YQU _ _ _ 2(YIu _ _ _ L2)_ _ _);vm_cast_no_check(eq_refl(Some p_get)). }
assert(E:Ycj root start Erase ep_fix).
{ intros s r t k At M Ev Nt W.
assert(S:List.Forall(Ycg Erase s)e3).
{ rewrite List.Forall_forall;intros x I ps p sh Decl u o v h R.
exact(proj1(List.Forall_forall _ _)L3 x I ps p sh Decl u o v h(Yn _ _ _ _ _ _ At R)). }
assert(D:List.Forall(Ycg Erase s)ds_fix).
{ constructor;[|exact S]. refine(YhB _ _ "destroy_storage" YDV Yqd _ _).
- vm_cast_no_check(eq_refl(Some YDV)).
- intros u o v h R _;exact(A s At u R o v h). }
assert(B:List.Forall(Ycg Erase s)ads_fix).
{ constructor;[|exact D]. refine(YhB _ _ "destroy_account" Destroy dp_fix _ _).
- vm_cast_no_check(eq_refl(Some Destroy)).
- refine(YQU _ _ _ 2(YIu _ _ _ D)_ _ _);vm_cast_no_check(eq_refl(Some dp_fix)). }
assert(C:List.Forall(Ycg Erase s)cs_fix).
{ constructor;[|exact B]. refine(YhB _ _ "modify_state_commit" Commit cp_fix _ _).
- vm_cast_no_check(eq_refl(Some Commit)).
- refine(YQU _ _ _ 2(YIu _ _ _ B)_ _ _);vm_cast_no_check(eq_refl(Some cp_fix)). }
refine(YQU _ _ _ 2(YIu _ _ _ C)Erase ep_fix _ s r t k(reached_root _ _)M Ev Nt W);vm_cast_no_check(eq_refl(Some ep_fix)). }
assert(G:List.Forall(Ycg root start)es_fix).
{ constructor;[|exact L3]. refine(YhB _ _ "clear_account_preserving_balance" Erase ep_fix _ E);vm_cast_no_check(eq_refl(Some Erase)). }
refine(YNd root start[]_(YIu _ _ _ G) (List.Forall_nil _)_ _ _);vm_cast_no_check(eq_refl(Some live_row_fix)).
Qed.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YaqM)deletion_row(Ya3U item_price)live_row_fix YamD.
Lemma del_paid_is:paid_scan(below(strlit "i")YaqM)deletion_row(Ya3U item_price)live_row_fix YamD=del_paid_price.
Proof. vm_cast_no_check(eq_refl del_paid_price). Qed.
Theorem deletions_paid_fix:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>Ych YrH QG.entry_call(set_clock k s0)Qa1w.Y7D del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YbFu(set_clock k s0)YamD))by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YbEI A B) (YaI _ _ Dels Yjvd)))).
intros input ctxt s0 k(Facts & (L & _) & Count & Live);unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(YIu QG.entry_call(set_clock k s0)YoU L)as E.
rewrite <-del_paid_is;refine(Yem6 _ M YrH item_price live_row_fix YamD _ _ Count _ _).
- apply N.ltb_lt;vm_cast_no_check(eq_refl true).
- apply N.leb_le;vm_cast_no_check(eq_refl true).
- destruct item_decl as(ps & rt & D);exact(E _ ps Ybth rt item_price D YeCf).
- exact(Yjvy_fix _ _ L Live).
Qed.
End DelFix.

Module TxFix.
Import QT6 Lia.
Import panLang ffi.
Import string mlstring Base extra GasLimit Submission Relations panSem lemmas asm finite_map alist panProps words.
Import alignment option ZArith Classical SourceAllocation Ast Challenge NatE Observations SourceSemantics SubmissionModel pan_commonProps HostMemory Classical_Prop.
Import list rich_list FunctionalExtensionality PropExtensionality List.
Import QQ QG QN QJ Qaa.
Import QT Qn0.
Import Qaw Qam Q5p.
Import Q9G Qc1.
Import Qiu Qb0 Qcg QaTl QadV.
Import Qfa.
Import Qanm QasC QaWg QaH Qay.
Import QaU Qgi Qgl.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaU Qaa QvI Qa2s QaVJ Qb09 Qh4 QnC QaPE QaT8 Qt9 QuR Qa1w.
Import QmQ Qat4 QaQQ Qam Qb0 Q0K QaSb Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qb0J QbQS QiJ Q5l Qws Qb6W Qb6X Qbvl QaaI QJv.
Import QKE QbL3 Qb0M QbcM QbVz Qcfa Qb0 FramesFix.
Definition YrH:=R_exec.
Lemma modexp_paid {F} root(start:state 64 F):
 Ych YrH root start(Yh guestFn_pre_modexp)RateModexp.price.
Proof.
intros s At M H.
refine(Q5l.YPG RateFrames.R_exec YrH s (Yh guestFn_pre_modexp) _ _ _ M H(RateModexp.paid root start s At M H));
[apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
Qed.
Theorem tx_frame_seed:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
 Ych YrH QG.entry_call start(Yh guestFn_run_frames)FramesFix.open_frames_total /\
 Ych YrH QG.entry_call start(Yh guestFn_set_delegation)SignerFix.signer_flat).
Proof.
intros A C;exact(YaI _ _ (FramesFix.open_frames_hold A C)
 (SignerFix.signer_delegation(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C))).
Qed.
Import QdYm QbRh Qcfb QaBO QbQ8 Qco4 Qb7J Qcfe.
Definition pre_seed:list(mlstring*N):=(strlit "state_restore",RestoreFix.open_fee)::((strlit "pre_modexp",RateModexp.price)::(strlit "run_frames",FramesFix.open_frames_total)::[(strlit "set_delegation",SignerFix.signer_flat)]).
Import QcQ QbVP.
Definition tail_tx:=(strlit "state_restore",Q4n.YRm)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yh7 tail_tx) []Yiv with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yh7 tail_tx) []Yiv=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Definition depth_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)pre_seed
[strlit "run_precompile";strlit "frame_prologue";strlit "frame_start";strlit "depth0_prepare";strlit "process_message"]with Some l=>l|None=>[]end.
Lemma depth_checked:way_table[] (Yh7 sign_tx)pre_seed[strlit "run_precompile";strlit "frame_prologue";strlit "frame_start";strlit "depth0_prepare";strlit "process_message"]=Some depth_rows.
Proof. vm_cast_no_check(eq_refl(Some depth_rows)). Qed.
Lemma tail_position:QbVR.stop_at 6%nat creation_body=Yiv.
Proof. reflexivity. Qed.
Local Abbreviation creation_quote:=(QbVR.prefix_quote 10%nat tail_fee(YKK[] (Yh7 sign_tx)) (Yh7 sign_tx) (Ydb depth_rows)6%nat).
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Import WarmLoopsFix QbVP.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Y6E p then true else Yacz p.
Definition live_fee(p:prog 64):=if warm_mark p then QaSb.YcFl+QvI.scan_cost(QvI.below(strlit "i")YadB)warm_body WarmFix.YdgW(address_limit+1)
else if Y6E p then QaSb.YcBR+QvI.scan_cost(QvI.below(strlit "i")Ya6z)YWU WarmFix.key_fee slot_room
else DelFix.del_paid_price.
Local Abbreviation pre_plain:=(deep_quote live_mark live_fee(YKK tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb pre_rows)400%nat).
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yh7 sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(Yakd+0)+exit_fee).
Import QcA8.
Definition low_builder:=BuilderFix.billed_flat.
Definition low_both:=BuilderFix.billed_bytes.
Definition small_entry:=Eval vm_compute in 1+(YI YbG+(low_builder+0)+small_exit).

Definition Y8d:=TxMergeFix.Y8d.
Definition Yfe0:=TxMergeFix.Yfe0.
Definition both_bytes:=low_both+Y8d.
Import QbIH Qb7K.
Local Abbreviation small_quote:=(QbIH.surcharge YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)).
Import QcSd Qaw.
Definition first_op:=Qc1.fresh_tx_call.
Definition later_op:=YdF false.
Local Abbreviation first_quote:=(row_price[] (Yh7 sign_tx) []first_op).
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YOa first_quote first_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma later_ok:YOa(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=YrH.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque QbIH.surcharge QbVR.prefix_quote Yh7 YoU message_rows row_table way_table exit_price row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.
Theorem both_local:Ybmu QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)SignerFix.signer_flat ->
(WarmFix.evidence start /\ row_counts start) ->YaaG QG.entry_call start tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
Ych YrH QG.entry_call start(Yh guestFn_state_restore)RestoreFix.open_fee ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
Ych YrH QG.entry_call start Y7D DelFix.del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->Ych YrH Yar x(Yh guestFn_run_frames)FramesFix.open_frames_total ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga credit_rate x Yar(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Restore Quick Merge Sweep x Rx Mx Hx Destroy Frames d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(Yfu _ _ _ _ Qdhe.YilL));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb pre_seed))by exact(Y38 _ _ _ _ _ _ _ YkLA(YoE _ _ _ _ _ _ _ Rx Restore) (Y38 _ _ _ _ _ _ _ YkbT(modexp_paid Yar x) (Y38 _ _ _ _ _ _ _ YcNt Frames(Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)pre_seed depth_rows Seed depth_checked)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb create_rows)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb pre_rows)400%nat YrH Yar x(YNd Yar x tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end)Cheap).
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ybmu Yar x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed.
pose proof(QbIH.surcharge_ok YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ych credit_rate Yar x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(Later z Rz Mz Hz). }
pose proof(YeSp credit_rate Yar x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QbL3 RateHashes.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yh7 YoU)both_iteration_rows Yd1 with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YOa(row_price[] (Yh7 YoU)both_iteration_rows Yd1)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_cast_no_check(eq_refl both_transactions_price). Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ycg QG.entry_call start)YoU ->Ych both_rate QG.entry_call start Yar small_flat ->
Ych both_rate QG.entry_call start Yd1 both_iteration_flat.
Proof.
intros G P;refine(Yatu both_rate QG.entry_call start[] (Yh7 YoU)both_iteration_rows Yd1 both_iteration_flat(YIu _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Y38 _ _ _ _ _ _ _ YcNB P(Y38 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yakm _ _ _))).
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros s At Ms Hs;refine(YPG decode_rate both_rate _ _ _ _ _ Ms Hs(RateHashes.transaction_ok _ _ s At Ms Hs));[apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
Qed.
End Transaction.
(* The normal-row path can spend the smaller frame cap after successful return. *)
Definition normal_pre_seed:list(mlstring*N):=(strlit "state_restore",RestoreFix.YdQI)::((strlit "pre_modexp",RateModexp.price)::(strlit "run_frames",FramesFix.joint_frames_total)::[(strlit "set_delegation",SignerFix.signer_flat)]).
Definition normal_depth_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)normal_pre_seed
[strlit "run_precompile";strlit "frame_prologue";strlit "frame_start";strlit "depth0_prepare";strlit "process_message"]with Some l=>l|None=>[]end.
Lemma normal_depth_checked:way_table[] (Yh7 sign_tx)normal_pre_seed[strlit "run_precompile";strlit "frame_prologue";strlit "frame_start";strlit "depth0_prepare";strlit "process_message"]=Some normal_depth_rows.
Proof. vm_cast_no_check(eq_refl(Some normal_depth_rows)). Qed.
Local Abbreviation normal_creation_quote:=(QbVR.prefix_quote 10%nat tail_fee(YKK[] (Yh7 sign_tx)) (Yh7 sign_tx) (Ydb normal_depth_rows)6%nat).
Definition normal_creation_fee:=Eval vm_compute in match normal_creation_quote creation_body with Some v=>v|None=>0 end.
Lemma normal_creation_checked:normal_creation_quote creation_body=Some normal_creation_fee.
Proof. vm_cast_no_check(eq_refl(Some normal_creation_fee)). Qed.
Definition normal_create_rows:=(strlit "process_create_message",normal_creation_fee)::normal_depth_rows.
Definition normal_pre_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)normal_create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma normal_pre_rows_are:way_table[] (Yh7 sign_tx)normal_create_rows[strlit "process_message_call"]=Some normal_pre_rows.
Proof. vm_cast_no_check(eq_refl(Some normal_pre_rows)). Qed.
Local Abbreviation normal_pre_plain:=(deep_quote live_mark live_fee(YKK tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb normal_pre_rows)400%nat).
Local Abbreviation normal_small_quote:=(QbIH.surcharge YrH small_entry normal_pre_plain(Yh7 sign_tx) (Ydb normal_pre_rows)).
Definition normal_later_cost:=Eval vm_compute in match normal_small_quote later_op with Some n=>n|None=>0 end.
Lemma normal_later_ok:YOa(normal_small_quote later_op)normal_later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition normal_small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+normal_later_cost-credit_rate*22000).
Lemma normal_reduced:forall d,1+N.max first_cost(first_cost+(normal_later_cost+both_bytes*d)-credit_rate*22000)<=normal_small_flat+both_bytes*d.
Proof.
intros d;change normal_small_flat with(1+N.max first_cost(first_cost+normal_later_cost-credit_rate*22000));lia.
Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque QbIH.surcharge QbVR.prefix_quote Yh7 YoU message_rows row_table way_table exit_price row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.
Theorem normal_both_local:Ybmu QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)SignerFix.signer_flat ->
(WarmFix.evidence start /\ row_counts start) ->YaaG QG.entry_call start tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
Ych YrH QG.entry_call start Y7D DelFix.del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->Ych YrH Yar x(Yh guestFn_run_frames)FramesFix.joint_frames_total ->
Ych YrH Yar x(Yh guestFn_state_restore)RestoreFix.YdQI ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga credit_rate x Yar(normal_small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Sweep x Rx Mx Hx Destroy Frames Restore d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(Yfu _ _ _ _ Qdhe.YilL));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb normal_pre_seed))by exact(Y38 _ _ _ _ _ _ _ YkLA Restore (Y38 _ _ _ _ _ _ _ YkbT(modexp_paid Yar x) (Y38 _ _ _ _ _ _ _ YcNt Frames(Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)normal_pre_seed normal_depth_rows Seed normal_depth_checked)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb normal_create_rows)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ normal_creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)normal_create_rows normal_pre_rows Created normal_pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,normal_pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb normal_pre_rows)400%nat YrH Yar x(YNd Yar x tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end)Cheap).
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ybmu Yar x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ normal_later_ok)as Computed.
pose proof(QbIH.surcharge_ok YrH small_entry normal_pre_plain(Yh7 sign_tx) (Ydb normal_pre_rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op normal_later_cost Computed)as Later.
assert(Lift:Ych credit_rate Yar x later_op(normal_later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(Later z Rz Mz Hz). }
pose proof(YeSp credit_rate Yar x first_op later_op first_cost(normal_later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (normal_reduced d))).
Qed.
End Transaction.
End TxFix.

Module RowsFix.
Open Scope N_scope.
Definition row_fee:=Eval vm_compute in RateCharge.row_fee TxFix.both_rate TxFix.normal_small_flat.
End RowsFix.

Module LoopFix.
Open Scope N_scope.
Definition R_exec:=FramesFix.R_exec.
Definition both_bytes:=TxFix.both_bytes.
Definition C_new:=TxFix.both_rate.
Definition credit_rate:=TxFix.credit_rate.
Definition small_flat:=TxFix.small_flat.
Definition both_iteration_flat:=TxFix.both_iteration_flat.
Definition row_fee:=RowsFix.row_fee.
End LoopFix.

Module PoolFix.
Import Lia NArith panLang panSem Base HostMemory SourceSemantics QG Qgi Qgl Qb0 QmQ Qxn QiJ Qh4 Qb2.
Open Scope N_scope.
Definition R:=RateHashes.hashes_rate.
Definition carry p n:=covered_starts(fun _ _ s0 k=>
Yafd QG.entry_call(set_clock k s0)(Y0L p) ->
Qco6.finish_paid R QG.entry_call(set_clock k s0)YaW n).
Lemma settle rate cap b n x j:
R<=rate -> b+(rate-R)*cap<=n -> x<=cap ->j<=b+rate*x ->j<=n+R*x.
Proof.
intros L B X J;pose proof(N.mul_le_mono_l _ _ (rate-R) X).
replace rate with ((rate-R)+R) in J by lia.
rewrite N.mul_add_distr_r in J;lia.
Qed.
End PoolFix.

(* AttemptWave2 imports the layout, site and prefix lemmas under this name.
   The dependency already provides the same lemmas. *)
Module AttemptFix := DirectAttempt.
