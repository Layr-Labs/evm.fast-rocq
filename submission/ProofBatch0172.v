From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0002 ProofBatch0001 ProofBatch0006 ProofBatch0155 ProofBatch0154 ProofBatch0171 ProofBatch0119 ProofBatch0007 ProofBatch0041 ProofBatch0043 ProofBatch0015 ProofBatch0014 ProofBatch0017 ProofBatch0034 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0020 ProofBatch0011 ProofBatch0044 ProofBatch0021 ProofBatch0120 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0156 ProofBatch0165 ProofBatch0010 ProofBatch0012 ProofBatch0009 ProofBatch0157 ProofBatch0158 ProofBatch0160 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0026 ProofBatch0058 ProofBatch0054 ProofBatch0023 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0145 ProofBatch0134 ProofBatch0129 ProofBatch0099 ProofBatch0059 ProofBatch0068 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0028 ProofBatch0077 ProofBatch0024 ProofBatch0139 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0053 ProofBatch0039 ProofBatch0089 ProofBatch0128 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0047 ProofBatch0087 ProofBatch0086 ProofBatch0131 ProofBatch0146 ProofBatch0061 ProofBatch0025 ProofBatch0144 ProofBatch0161 ProofBatch0159 ProofBatch0029 ProofBatch0008 ProofBatch0032 ProofBatch0052 ProofBatch0038 ProofBatch0076 ProofBatch0037 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0064 ProofBatch0073 ProofBatch0040 ProofBatch0046 ProofBatch0056 ProofBatch0097 ProofBatch0055 ProofBatch0062 ProofBatch0079 ProofBatch0143 ProofBatch0060 ProofBatch0085 ProofBatch0114 ProofBatch0104 ProofBatch0124 ProofBatch0118 ProofBatch0127 ProofBatch0078 ProofBatch0132 ProofBatch0051 ProofBatch0148 ProofBatch0069 ProofBatch0072 ProofBatch0169 ProofBatch0168 ProofBatch0130 ProofBatch0074 ProofBatch0137 ProofBatch0115 ProofBatch0075 ProofBatch0135 ProofBatch0070 ProofBatch0141 ProofBatch0147 ProofBatch0149 ProofBatch0150 ProofBatch0113 ProofBatch0111 ProofBatch0049 ProofBatch0117 ProofBatch0050 ProofBatch0167 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0105 ProofBatch0101 ProofBatch0112 ProofBatch0166 ProofBatch0103 ProofBatch0096 ProofBatch0102 ProofBatch0027 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require Lia List Relations ZArith FunctionalExtensionality Arith Classical.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdpP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QfC QbQ QcL.
Import panProps.
Import QbY QfM QdIq QdpN.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdpO QcN QcO QJ QG.
Definition from_base:N:=343849698409456.
Definition decode_base:N:=343849698409350.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",337679252378161);(strlit "_decode_witness_node_mpt",337679252378128); (core_name,337679252378107)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu funded_prices)).
Proof.
refine(Ybn _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(YkVO witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply YdP;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Yz8.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdpP.
Module QdpQ.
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
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QyA QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QyV QB5 QBM QyA QBR QB3 QfM QzC QdpP QdpN.
Definition ws_prices:=paid_table(over Yke7)funded_prices Yke9.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu ws_layers)).
Proof.
refine(Ybn _ _ _(Yae _ _ Yke8 funded_environment)).
intros input ctxt s0 k(E&R).
exact(YkVO witness_rate _ _ _ Yke9 E _ _ R ws_checked).
Qed.
Import QcL Qfc FrameIterationWork.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdJn QdIp.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over Yke7)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu hot_layers)).
Proof.
refine(Ybn _ _ _(Yae _ _ Yke8 ws_environment)).
intros input ctxt s0 k(E&R).
refine(YkVO witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply Yz8;[exact R|].
intros ps p sh L;rewrite QdIp.alloc_lookup in L;injection L as _<- _;apply QdJn.alloc_paid.
Qed.
Definition sstore:=Eval vm_compute in match Ybu hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ybu hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Print sstore. Print sload.
Lemma hot_prices_checked:Ybu hot_layers(strlit "op_sstore")=Some sstore/\ Ybu hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import QiX.
Definition hot_rows:list YbU:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
End QdpQ.
Module QdpR.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka.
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
Import Qbb QT Qao QN QQ Qa6 QuP QbY QcX Qab.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF QdpN.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdpN.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->List.Forall(Ycq lean_rate root start)QdpQ.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdpQ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdpQ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import Qdbj QGX QtG.
Definition split_rows price m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(QdpQ.hot_rows++YkkO lean_rate m[Yeu price]).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->Yw6 root start f args out) ->List.Forall(Ycq lean_rate root start)R ->Yyg lean_rate m R split_all=Some n ->YbF lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YkiC s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YDW(YJk lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YJk in Q.
destruct(walk_ok lean_rate _ Yfb R root start A(YjR root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yb8 YlO in Yyg lean_rate m(split_rows price m)split_all.
  Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaN(Yb8 YlO)) [(dispatch_name,done_flat)]Ye2 with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaN(Yb8 YlO)) [(dispatch_name,done_flat)]Ye2=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Ycq lean_rate root start(Yeu price) -> (let m:=Yb8 gs in Yyg lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ Check).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold YkkO;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YNm[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yfb(exit_rows m)200[]Ybq.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yei(exit_cost(Yb8 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)lower_given ->YbF lean_rate root start Ybq revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yfb _ root start(Yi1 _ _ _ G) (YjR root start)_ 200%nat _[]_ s(YeG _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNj.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh lean_rate s YR price).
Theorem finished_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given Qdbk.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ QdpQ.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu QdpN.witness_rate YR s(QfM.Ybu QdpQ.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,done_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO pre_new done_flat(Qdbj.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YHA _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya9 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yeq _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya9 YR s)new_given).
{ constructor;[|exact G].
refine(Yeq _ _ "incorporate_child_on_success" YNw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya9 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yeq _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya9 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Ye2 Ybq) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ye2 Ybq)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(28+revert_exit_flat))eq_refl _).
refine(YX7 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdpR.
Module QdpS.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX QpF QcL Qka.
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
Import Qbb QT Qao QN QQ Qa6 QuP QbY QcX Qab.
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
Import QG Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 Qu4 QFx QsT QMY QMN Qta QIy QMZ QM0 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF QdpN.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdpN.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->List.Forall(Ycq lean_rate root start)QdpQ.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdpQ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdpQ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import Qdbj QtG QdpR QBj QBs.
Definition restore_given:=List.app QBj.new_given[(strlit "state_restore",YIM)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yei(exit_cost(Yb8 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)lower_given ->YbF lean_rate root start Ybq revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yfb _ root start(Yi1 _ _ _ G) (YjR root start)_ 200%nat _[]_ s(YeG _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdNj.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh lean_rate s YR price).
Theorem finished_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given Qdbk.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ QdpQ.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu QdpN.witness_rate YR s(QfM.Ybu QdpQ.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,done_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO pre_new done_flat(Qdbj.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YHA _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya9 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yeq _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya9 YR s)new_given).
{ constructor;[|exact G].
refine(Yeq _ _ "incorporate_child_on_success" YNw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya9 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yeq _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya9 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Ye2 Ybq) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ye2 Ybq)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(YX7 _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdpS.
Module QdpT.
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
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka.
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
Import Qbb QT Qao QN QQ Qa6 QuP QbY QcX Qab.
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
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import QcO Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF QdpN.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdpN.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->List.Forall(Ycq lean_rate root start)QdpQ.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdpQ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdpQ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(QdpQ.hot_rows++Ykf0 lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->Yw6 root start f args out) ->List.Forall(Ycq lean_rate root start)R ->Yyg lean_rate m R split_all=Some n ->YbF lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YkiC s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YDW(YJk lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YJk in Q.
destruct(walk_ok lean_rate _ Yfb R root start A(YjR root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yb8 YlO in Yyg lean_rate m(split_rows m)split_all.
  Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=Yb8 gs in Yyg lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yi1 _ _ _ G)_ Check).
unfold split_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykf2 _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YNm[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yfb(exit_rows m)200[]Ybq.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiB)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yei(exit_cost(Yb8 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)lower_given ->YbF lean_rate root start Ybq revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yfb _ root start(Yi1 _ _ _ G) (YjR root start)_ 200%nat _[]_ s(YeG _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor].
- intros x a v A;discriminate A.
Qed.
Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaN(Yb8 YlO)) [(dispatch_name,mark_flat)]Ye2=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->YAy lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _ Given(Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ QdpQ.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu QdpN.witness_rate YR s(QfM.Ybu QdpQ.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,mark_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO mark_flat mark_checked Gm B). }
pose proof(YHA _ _ _ Gm)as Env.
assert(GU:List.Forall(Ya9 YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yeq _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ya9 YR s)new_given).
{ constructor;[|exact G].
refine(Yeq _ _ "incorporate_child_on_success" YNw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ya9 YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yeq _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ya9 YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Ye2 Ybq) (YaX s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ye2 Ybq)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ye2 Ybq) (1+(mark_select+5))eq_refl _).
refine(YX7 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaX s)))Hu).
Qed.
End QdpT.
Module QdpU.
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
Import QG Qg1 QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN Qgr QaR QbY.
Import Qc6 QJ.
Import QkB Qfc FrameIterationWork.
Import QiX QcL.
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
Import Qbb QT Qao QQ Qa6 QuP QbY Qab.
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
Import QG Qg1 QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN Qgr QaR QbY.
Import Qc6 QJ.
Import QkB Qfc FrameIterationWork.
Import QiX QcL Qf5 Qdbi.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Import Qcn Qc6.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbE s t j ->j+rate*room t<=price+rate*room s).
End QdpU.
Module QdpV.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qak Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QgA QyY Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QY QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qdq Qfe Qa3 Qdu Qc6 QcL QfM QtY Qtw.
Import Qtw.
Open Scope N_scope.
Import ListNotations.
Import Qn9 Qka QI3 QNJ Qfg Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLq QfM QMO QdUJ QdUS QdpU QdUN QdUU QOv.
Theorem hot_frames_from rate cheap dear terminal middle high clean:middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)rate middle) ->cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)rate cheap) ->YAy rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->YbF rate Yag sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal Yxd(Yxd+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi(Yae _ _ Split(Yae _ _ Med Cl)))(Yae _ _(Yae _ _(Yae _ _ Dear Done)Yl2D) (Yae _ _ YcE(YkfU _ 3(Yae _ _ YcE YeR)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Ye7 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkfT input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YXP cheap dear terminal rate _ _(YiE rate _ _ Yag sys YR terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdUU.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(reached_trans _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(reached_trans _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(Yl5N s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YFV _ _ _ P L)_)));lia.
Qed.
End QdpV.
Module QdpW.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork Qbe QbP.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT QN QaA Qa6 QuP QbY.
Import QdW Qf5 QcL QJl Qdbi Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import QbP Qe7 QfA QbQ.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI Qbe QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QI3 Qfg QOK Qdbi.
Import QO8 Qvd Qny Qmy Qii QnI Qnx.
Import QPX.
Import Base.
Import list.
Import QN QT Qbe QbQ QdW Qfc Qxb Qii Qf5 Qnx QnI Qmy Qln Qny QbP QoU QrR Qrj.
Import Lia List.
Import words alignment.
Import SourceSemantics.
Import QaR Qe3 QaA QbY QbP QT QN QdW Qbe QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition quick_low:YoP:=Yqd|+(strlit"u256_divmod",Yl4Z)|+(strlit"u256_div",Yl4b)|+(strlit"u256_mod",Yl4f)|+(strlit"u256_mulmod",YQI)|+(strlit"u256_addmod",YQI)|+(strlit"fn_mul",Yl4l)|+(strlit"trie_lookup",QNz.trie_lookup_price).
Lemma quick_low_env F:@Ydp F(YaN quick_low).
Proof.
unfold quick_low.
refine(Yy0 _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(QNz.trie_lookup_work F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl4m F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Yl4k F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Yl4j F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Yl4g F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(Yl4c F)]].
refine(Yy0 _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(Yl4a F)]].
exact(@YHT F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");Do(Row 400 "memeq" [top;top;(0,0)]);Do(Row 400 "memeq" [top;top;(8,8)]);Do(Row 400 "memeq" [top;top;(16,16)]);Do(Row 400 "memeq" [top;top;(20,20)]);Do(Row 400 "memeq" [top;top;(32,32)]);Do(Row 400 "memeq" [top;top;(40,40)]);Do(Row 400 "memeq" [top;top;(48,48)]);Do(Row 400 "memeq" [top;top;(52,52)]);Do(Row 400 "memeq" [top;top;(56,56)]);Do(Sink 300 "memeq");Do(Sink 300 "htab_has");Do(Sink 300 "is_warm_address");Do(Sink 300 "access_gas_cost");Do(Sink 300 "trap_with");Do(Sink 300 "alloc");Do(Row 400 "memcpy" [top;top;(0,0)]);Do(Row 400 "memcpy" [top;top;(1,1)]);Do(Row 400 "memcpy" [top;top;(3,3)]);Do(Row 400 "memcpy" [top;top;(8,8)]);Do(Row 400 "memcpy" [top;top;(12,12)]);Do(Row 400 "memcpy" [top;top;(20,20)]);Do(Row 400 "memcpy" [top;top;(21,21)]);Do(Row 400 "memcpy" [top;top;(24,24)]);Do(Row 400 "memcpy" [top;top;(28,28)]);Do(Row 400 "memcpy" [top;top;(32,32)]);Do(Row 400 "memcpy" [top;top;(40,40)]);Do(Row 400 "memcpy" [top;top;(44,44)]);Do(Row 400 "memcpy" [top;top;(48,48)]);Do(Row 400 "memcpy" [top;top;(52,52)]);Do(Row 400 "memcpy" [top;top;(56,56)]);Do(Row 400 "memcpy" [top;top;(64,64)]);Do(Row 400 "memcpy" [top;top;(76,76)]);Do(Row 400 "memcpy" [top;top;(80,80)]);Do(Row 400 "memcpy" [top;top;(88,88)]);Do(Row 400 "memcpy" [top;top;(96,96)]);Do(Row 400 "memcpy" [top;top;(112,112)]);Do(Row 400 "memcpy" [top;top;(144,144)]);Do(Row 400 "memcpy" [top;top;(160,160)]);Do(Row 400 "memcpy" [top;top;(184,184)]);Do(Row 400 "memcpy" [top;top;(192,192)]);Do(Sink 300 "memcpy");Do(Sink 300 "htab_grow");Do(Sink 300 "htab_new_node");Do(Sink 300 "htab_new_leaf");Do(Sink 300 "htab_first_diff");Do(Sink 300 "htab_new_internal");Do(Sink 300 "htab_set");Do(Sink 300 "htab_get");Do(Sink 300 "record_pre_state_read");Do(Sink 300 "heap_mark");Do(Row 400 "memzero" [top;(8,8)]);Do(Row 400 "memzero" [top;(12,12)]);Do(Row 400 "memzero" [top;(16,16)]);Do(Row 400 "memzero" [top;(20,20)]);Do(Row 400 "memzero" [top;(24,24)]);Do(Row 400 "memzero" [top;(32,32)]);Do(Row 400 "memzero" [top;(63,63)]);Do(Row 400 "memzero" [top;(64,64)]);Do(Row 400 "memzero" [top;(80,80)]);Do(Row 400 "memzero" [top;(88,88)]);Do(Row 400 "memzero" [top;(96,96)]);Do(Row 400 "memzero" [top;(104,104)]);Do(Row 400 "memzero" [top;(120,120)]);Do(Row 400 "memzero" [top;(128,128)]);Do(Row 400 "memzero" [top;(136,136)]);Do(Row 400 "memzero" [top;(176,176)]);Do(Row 400 "memzero" [top;(192,192)]);Do(Row 400 "memzero" [top;(200,200)]);Do(Row 400 "memzero" [top;(248,248)]);Do(Row 400 "memzero" [top;(256,256)]);Do(Row 400 "memzero" [top;(280,280)]);Do(Sink 300 "memzero");Do(Sink 300 "keccak_f1600");Do(Sink 300 "keccak_absorb_block");Do(Row 400 "keccak256" [top;(20,20);top]);Do(Row 400 "keccak256" [top;(24,24);top]);Do(Row 400 "keccak256" [top;(32,32);top]);Do(Row 400 "keccak256" [top;(64,64);top]);Do(Sink 300 "keccak256");Do(Row 400 "key_to_nibbles" [top;(20,20);top]);Do(Row 400 "key_to_nibbles" [top;(32,32);top]);Do(Sink 300 "key_to_nibbles");Do(Sink 300 "mpt_fail");Do(Sink 300 "trie_walk");Do(Sink 300 "trie_lookup");Do(Sink 300 "heap_release");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_fail");Do(Sink 300 "rlp_read_length");Do(Sink 300 "rlp_item_header");Do(Sink 300 "scratch_mark");Do(Sink 300 "scratch_release");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "rlp_list_count");Do(Sink 300 "rlp_item");Do(Sink 300 "rlp_decode_fully");Do(Sink 300 "rlp_item_total_unchecked");Do(Sink 300 "rlp_list_to_slices");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "acct_new");Do(Sink 300 "acct_empty");Do(Sink 300 "get_account");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "acct_copy");Do(Sink 300 "u256_is_zero");Do(Sink 300 "acct_is_empty");Do(Sink 300 "add_sat");Do(Sink 300 "bswap64");Do(Sink 300 "address_to_u256");Do(Sink 300 "bit_length64");Do(Sink 300 "be_top_bit");Do(Sink 300 "block_env");Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);Do(Sink 300 "buffer_read");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "sk_make");Do(Sink 300 "nodedb_lookup");Do(Sink 300 "ws_get_code");Do(Sink 300 "get_code");Do(Sink 300 "ext_code_of");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "calculate_message_call_gas");Do(Sink 300 "ceil32");Do(Sink 300 "charge_gas");Do(Sink 300 "charge_state_gas");Do(Sink 300 "sat_word");Do(Sink 300 "words_of");Do(Sink 300 "mul64x64");Do(Sink 300 "memory_gas_cost");Do(Sink 300 "extend_memory_cost1");Do(Sink 300 "frame_mem_alloc");Do(Sink 300 "extend_memory");Do(Sink 300 "charge_with_memory");Do(Sink 300 "check_gas");Do(Sink 300 "scratch_alloc");Do(Sink 300 "msg_new_scratch");Do(Sink 300 "child_message");Do(Sink 300 "code_imm");Do(Sink 300 "compact_to_nibbles");Do(Sink 300 "rlp_be_len");Do(Sink 300 "rlp_put_be");Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_header_len");Do(Sink 300 "rlp_list_header_len");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "compute_create2_contract_address");Do(Sink 300 "compute_jumpdests");Do(Sink 300 "stack_pop");Do(Sink 300 "pc_add");Do(Sink 300 "copy_from_buffer");Do(Sink 300 "jset");Do(Sink 300 "set_account");Do(Sink 300 "htab_item");Do(Sink 300 "htab_del");Do(Sink 300 "jdel");Do(Sink 300 "destroy_storage");Do(Sink 300 "destroy_account");Do(Sink 300 "modify_state_commit");Do(Sink 300 "set_code");Do(Sink 300 "create_finish");Do(Sink 300 "min");Do(Sink 300 "credit_state_gas_refund");Do(Sink 300 "decode_single");Do(Sink 300 "decode_witness_to_mpt");Do(Sink 300 "u256_to_digits");Do(Sink 300 "digits_len");Do(Sink 300 "digits_to_u256");Do(Sink 300 "div64by32");Do(Sink 300 "nlz32");Do(Sink 300 "divmnu");Do(Sink 300 "digits_divmod");Do(Sink 300 "st_be32");Do(Sink 300 "st_be64");Do(Sink 300 "u256_to_be32");Do(Sink 300 "lst_push");Do(Sink 300 "log_append");Do(Sink 300 "emit_transfer_log");Do(Sink 300 "extend_memory_cost2");Do(Sink 300 "state_restore");Do(Sink 300 "refill_frame_state_gas");Do(Sink 300 "frame_halt");Do(Sink 300 "htab_truncate");Do(Sink 300 "rollback_child_access");Do(Sink 300 "incorporate_child_on_error");Do(Sink 300 "set_retdata");Do(Sink 300 "stack_push");Do(Sink 300 "htab_union_into");Do(Sink 300 "incorporate_child_on_success");Do(Sink 300 "frame_mem_release");Do(Sink 300 "frame_exception");Do(Sink 300 "frame_mem_mark");Do(Sink 300 "lst_new_scratch");Do(Sink 300 "htab_new_scratch");Do(Sink 300 "htab_count");Do(Sink 300 "frame_new");Do(Sink 300 "frame_open");Do(Sink 300 "u256_lt");Do(Sink 300 "u256_sub");Do(Sink 300 "u256_add");Do(Sink 300 "move_ether");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "state_snapshot");Do(Sink 300 "mark_account_created");Do(Sink 300 "increment_nonce");Do(Sink 300 "warm_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "stor_lookup");Do(Sink 300 "ws_storage_trie");Do(Sink 300 "ws_get_storage");Do(Sink 300 "get_storage");Do(Sink 300 "get_storage_original");Do(Sink 300 "get_transient_storage");Do(Sink 300 "htab_new");Do(Sink 300 "is_valid_jumpdest");Do(Sink 300 "is_warm_storage_key");Do(Sink 300 "iso_horner_fp");Do(Sink 300 "iso_horner_fp2");Do(Sink 300 "iso_map_g1");Do(Sink 300 "iso_map_g2");Do(Sink 300 "swu_sqrt_division_fp2");Do(Sink 300 "swu_g2");Do(Sink 300 "map_fp2_to_g2");Do(Sink 300 "swu_sqrt_division_fp");Do(Sink 300 "swu_g1");Do(Sink 300 "map_fp_to_g1");Do(Sink 300 "max");Do(Sink 300 "node_new_branch");Do(Sink 300 "node_new_ext");Do(Sink 300 "node_new_hashed");Do(Sink 300 "node_new_leaf");Do(Sink 300 "op_add");Do(Sink 300 "u256_add_carry");Do(Sink 300 "udivmod");Do(Sink 300 "u256_divmod");Do(Sink 300 "u256_mod");Do(Sink 300 "u256_addmod");Do(Sink 300 "op_addmod");Do(Sink 300 "op_address");Do(Sink 300 "op_and");Do(Sink 300 "to_address_masked");Do(Sink 300 "warm_after_charge");Do(Sink 300 "op_balance");Do(Sink 300 "op_basefee");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_blobhash");Do(Sink 300 "track_ancestor_access");Do(Sink 300 "op_blockhash");Do(Sink 300 "u256_limb");Do(Sink 300 "u256_byte");Do(Sink 300 "stack_push_word");Do(Sink 300 "op_byte");Do(Sink 300 "op_calldatacopy");Do(Sink 300 "op_calldataload");Do(Sink 300 "op_calldatasize");Do(Sink 300 "op_caller");Do(Sink 300 "op_callvalue");Do(Sink 300 "op_chainid");Do(Sink 300 "u256_bit_length");Do(Sink 300 "op_clz");Do(Sink 300 "op_codecopy");Do(Sink 300 "op_codesize");Do(Sink 300 "op_coinbase");Do(Sink 300 "require_not_static");Do(Sink 300 "op_stop");Do(Sink 300 "u256_mul");Do(Sink 300 "op_mul");Do(Sink 300 "op_sub");Do(Sink 300 "u256_div");Do(Sink 300 "op_div");Do(Sink 300 "u256_neg");Do(Sink 300 "u256_abs");Do(Sink 300 "u256_sdiv");Do(Sink 300 "op_sdiv");Do(Sink 300 "op_mod");Do(Sink 300 "u256_smod");Do(Sink 300 "op_smod");Do(Sink 300 "u256_mul_full");Do(Sink 300 "u256_mulmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_byte_length");Do(Sink 300 "u256_bit");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_shl");Do(Sink 300 "u256_or");Do(Sink 300 "u256_not");Do(Sink 300 "u256_and");Do(Sink 300 "u256_signextend");Do(Sink 300 "op_signextend");Do(Sink 300 "stack_push_bool");Do(Sink 300 "op_lt");Do(Sink 300 "u256_gt");Do(Sink 300 "op_gt");Do(Sink 300 "u256_slt");Do(Sink 300 "op_slt");Do(Sink 300 "u256_sgt");Do(Sink 300 "op_sgt");Do(Sink 300 "u256_eq");Do(Sink 300 "op_eq");Do(Sink 300 "op_iszero");Do(Sink 300 "op_or");Do(Sink 300 "op_xor");Do(Sink 300 "op_not");Do(Sink 300 "op_shl");Do(Sink 300 "u256_shr");Do(Sink 300 "op_shr");Do(Sink 300 "u256_sar");Do(Sink 300 "op_sar");Do(Sink 300 "op_keccak");Do(Sink 300 "op_origin");Do(Sink 300 "op_gasprice");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_returndatasize");Do(Sink 300 "op_returndatacopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_timestamp");Do(Sink 300 "op_number");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_gaslimit");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_slotnum");Do(Sink 300 "op_pop");Do(Sink 300 "op_mload");Do(Sink 300 "op_mstore");Do(Sink 300 "op_mstore8");Do(Sink 300 "warm_storage_key");Do(Sink 300 "op_sload");Do(Sink 300 "set_storage");Do(Sink 300 "op_sstore");Do(Sink 300 "op_jump");Do(Sink 300 "op_jumpi");Do(Sink 300 "op_pc");Do(Sink 300 "op_msize");Do(Sink 300 "op_gas");Do(Sink 300 "op_jumpdest");Do(Sink 300 "op_tload");Do(Sink 300 "set_transient_storage");Do(Sink 300 "op_tstore");Do(Sink 300 "op_mcopy");Do(Sink 300 "op_push");Do(Sink 300 "op_dup");Do(Sink 300 "stack_swap_positions");Do(Sink 300 "op_swap");Do(Sink 300 "op_log");Do(Sink 300 "op_dupn");Do(Sink 300 "op_swapn");Do(Sink 300 "op_exchange");Do(Sink 300 "op_return");Do(Sink 300 "op_revert");Do(Sink 300 "op_selfdestruct");Do(Sink 300 "rmd_f");Do(Sink 300 "rmd_k");Do(Sink 300 "rmd_kp");Do(Sink 300 "st_le32");Do(Sink 300 "st_le64");Do(Sink 300 "u256_fits_word");Do(Sink 300 "u256_from_word")].
Definition fixed:state2:=List.fold_left(YkVm trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply YkVo;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YQS F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known Yb8 all_loops Yl4t.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(Yb8 P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in Yl4t(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(Ya9 root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Yi1 root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YCW root start op_loops.
Proof.
exact(YkUe root start _(Yl4u F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End QdpW.
Module QdpX.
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
Import QU QT Qap QQ QN QbQ Qbu QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import panSem panProps.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QbQ QJs QHK Qii QJi Qbu QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QAQ QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX.
Import Qbb QT QN QQ Qap QaA Qa6 QuP QbY.
Import QU.
Import Qc6 QdW Qf5 QcL QJl Qn9 QdNj Qdbi Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QU Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb Qdu Qc6 QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 QI3 QNJ Qfg QOK Qdbi.
Import QO8 Qvd Qny Qii QnI.
Import Base.
Import Qbu Qap QN QT QU QQ QbQ QdW Qfc Qii Qf5 QnI Qny QoU QrR Qrj.
Import Lia List.
Import QdW Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd QEu Qkr QmN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=YeA f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=YeA f(strlit "alloc")||YeA f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAE.YHN evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAE.YDd evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YHN evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(YdD f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAE.YHN evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(YdD f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAE.YDd evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(YdD f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAE.YDd evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAE.YHN evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAE.YDd evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes(c:word 64):32<=w2n(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2)mod 18446744073709551616=2*q/\r=q)by(exists(((a*2)mod 18446744073709551616)/2),(((a*2)mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q&_& -> &_);lia.
Qed.
Lemma alloc_entry:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP(locals s) (strlit "ncap")=Some(ValWord(word_mul c(n2w 2))).
Definition eats(I:state 64 F ->Prop)p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s/\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I(Dec key sh e q)d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;exact(Q(set_var key v s)z o(K s v Is Ev)M H B S).
Qed.
Definition still(p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->QcL.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(Yl50 p s u _ St L S)as X;discriminate X.
- destruct(YeC p s u None Fl M H L eq_refl)as(X&Y).
assert(Iu:even u)by(destruct Is as(c&C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(YI _ _ _ _ L M)Y E S)as(X2&Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->eats even q b ->eats even(DecCall key sh(strlit "alloc") [e]q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite<-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(Y87 en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YI _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:QcL.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(YeC p s t r Ok M H E(YTe r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats(fun _=>True) (Yh guestFn_htab_grow)32.
Proof.
refine(eats_dec _(fun _=>True)_ _ _ _ _ _(fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP(locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as<-;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v(c&C)_;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w(c&C)Ev;cbn[eval]in Ev.
replace w with(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as<-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match YaN Yqd(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yb9 F YF(Yh guestFn_htab_grow)grow_flat.
Proof. refine(YkeB Yqd "htab_grow" _ _ YHT _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Ybx lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(YdD m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End QdpX.
Module QdpY.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP Qbd QbY Qab.
Import Quy QMm Qu1 Qu4 QtJ QMN QM0.
Import QdpR QBj QdpS QdW QDA Qf5 QcL QcX QDP QGX QJl Qdbi Qq0 Qdbn.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ Qbd FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL QfM Ql7.
Import QtJ QGY QI3 Qfg Quy QfM Qu1 Qu4 QOK QPB Qdbi QdpT QdpR Qdbs QdpS.
Import Qdbn QdpR QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QdpW.
Import QdpX.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match QfM.Ybu QdpQ.hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:Yei(grow lean_rate(op_rows extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbU:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:YbU:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=Yff lean_rate T X 200 late_names(ws_row::Yff lean_rate T X 200 tab_names[Yeu pre_new;decode_row]).
Definition op_base T X P:=YgQ lean_rate T X P 200 late_names(ws_row::YgQ lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=YgQ lean_rate T X P 200 YOw(op_base T X P).
Definition op_high T X P:=YgQ lean_rate T X P 200 YFc(op_mid T X P).
Definition op_exit T X P:=YgQ lean_rate T X P 200 YNm(op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_mid T X P))paid_ranges.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:Yei mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of(op_arm T X P(op_high T X P))split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.
Definition op_select R:=awalk lean_rate(op_rows extras)op_loops[]R 200[]Ye2.
Definition select_flat_of:=match op_select[(dispatch_name,([top],high_flat))]with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.
Definition exit_given:=List.app extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid(op_rows extras)X in awalk lean_rate T X P(op_exit T X P)200[]Ybq.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.
Lemma exit_checked:Yei exit_quote exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk op_rows op_loops Yff YgQ grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu pre_new).
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Lemma decode_holds:Ycq lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QfM.Ybu QdpQ.hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QcL.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(QdpR.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:Ycq lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start)100%nat _[]_ s(YeG _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
Lemma paid_hold:List.Forall(Ycq lean_rate root start) (op_paid(op_rows extras)op_loops).
Proof.
unfold op_paid;apply Ynw;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply Ynw;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall(Ya9 root start)P ->List.Forall(Ybx lean_rate root start) (op_base(op_rows P)op_loops(op_paid(op_rows extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(YH1 _ _ _ _ ws_holds)|]].
apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YH1 _ _ _)Q).
Qed.
Lemma mid_hold:List.Forall(Ybx lean_rate root start) (op_mid(op_rows extras)op_loops(op_paid(op_rows extras)op_loops)).
Proof. unfold op_mid;apply YTU;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.
End Alive.
End QdpY.
Module QdpZ.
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
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QbQ QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Import Q0L Q0S.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QAQ QaR Qb5 QbY.
Import Qc6 QJ QyV QfM.
Import QkB Qfc FrameIterationWork.
Import QCw QiX QcL.
Import words.
Import Qbb QT QN QQ Qap QaA Qa6 QuP QbY.
Import QMm QtJ.
Import QdpR QdpS Qc6 QdW QDA Qf5 QcL QJl Qn9 QdNj Qdbi Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QbQ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qht Qet QEb.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb QkB Qdu Qc6 QcL QfM QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 QtJ QI3 QNJ Qfg QfM QOK QPB Qdbi QdpT QdpR QdpS.
Import QdpR QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd QdpW Q0L Q0S Q2B.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbQ QlH QbY QaA.
Import QuM Qp5 Qjf Qe7 Qb5 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX QEu Qkr QmN QdpW.
Import QdpX Q2K QdpY.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition to_name:=strlit "decode_witness_to_mpt".
Definition node_name:=strlit "_decode_witness_node".
Definition to_body:=Yh guestFn_decode_witness_to_mpt.
Definition to_first:=match to_body with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition to_second:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition to_args1:=match to_body with DecCall _ _ _ a _=>a|_=>[]end.
Definition to_args2:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))=>a|_=>[]end.
Definition to_args3:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ a _))))=>a|_=>[]end.
Definition keep_hash:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq(If _ p _)_)))))=>p|_=>panLang.Skip end.
Definition hash_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Definition after_node:=Seq(If hash_guard keep_hash panLang.Skip) (panLang.Return(Var Local(strlit "nd"))).
Definition node_bind:=DecCall(strlit "nd")One node_name to_args3 after_node.
Definition lookup_shape:=match to_body with DecCall _ _ _ _(Seq _(DecCall _ s _ _ _))=>s|_=>One end.
Lemma to_shape:to_body=DecCall(strlit "is_empty")One(strlit "memeq")to_args1(Seq to_first(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))).
Proof. vm_compute;reflexivity. Qed.
Definition memeq_of:=match YaN(fst fixed) (strlit "memeq")with Some n=>n|None=>0 end.
Definition memeq_fee:=Eval vm_compute in memeq_of.
Definition nodedb_of:=match YaN(fst fixed) (strlit "nodedb_lookup")with Some n=>n|None=>0 end.
Definition nodedb_fee:=Eval vm_compute in nodedb_of.
Definition keep_of:=match Yzi(op_rows[])op_loops[]keep_hash with Some n=>n|None=>0 end.
Definition keep_fee:=Eval vm_compute in keep_of.
Lemma lows_checked:YaN(fst fixed) (strlit "memeq")=Some memeq_fee/\YaN(fst fixed) (strlit "nodedb_lookup")=Some nodedb_fee.
Proof. vm_cast_no_check(conj(eq_refl(Some memeq_fee)) (eq_refl(Some nodedb_fee))). Qed.
Lemma keep_checked:Yzi(op_rows[])op_loops[]keep_hash=Some keep_fee.
Proof. vm_cast_no_check(eq_refl(Some keep_fee)). Qed.
Definition small_quote p:=Yzi(op_rows[])op_loops[]p.
Lemma small_checked:(match small_quote to_first with Some n=>n<=?100|None=>false end)=true/\(match small_quote to_second with Some n=>n<=?100|None=>false end)=true.
Proof. vm_cast_no_check(conj(eq_refl true) (eq_refl true)). Qed.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+znode.
Print to_fee.
Lemma pays_enough:decode_fee+keep_fee+100<=lean_rate*32.
Proof. vm_compute;discriminate. Qed.
Lemma keep_calls:QaAE.avoids_exception evm_tag grow_calls keep_hash=true.
Proof. vm_compute;reflexivity. Qed.
Definition keep_rest:=match keep_hash with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma keep_shape:keep_hash=DecCall(strlit "h")One(strlit "alloc") [panLang.Const(n2w 32)]keep_rest.
Proof. vm_compute;reflexivity. Qed.
Lemma keep_floor:QcL.floor_ok keep_rest=true/\QcL.floor_ok(DecCall(strlit "is_empty")One(strlit "memeq")to_args1 panLang.Skip)=true/\ QcL.floor_ok(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2 panLang.Skip)=true.
Proof. vm_compute;auto. Qed.
Lemma guard_shape:hash_guard=Cmp asm.NotEqual(Var Local(strlit "nd")) (panLang.Const(n2w 0)).
Proof. reflexivity. Qed.
Definition node_body:=Yh guestFn__decode_witness_node.
Lemma node_checks:QcL.floor_ok node_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma node_decl:body_of(FLOOKUP Yi node_name)=node_body.
Proof. vm_compute;reflexivity. Qed.
Lemma steps_fit:YF to_body<=20/\YF(DecCall(strlit "r")lookup_shape(strlit "nodedb_lookup")to_args2(Seq to_second node_bind))<=20/\YF node_bind<=20/\YF after_node<=20/\ YF(If hash_guard keep_hash panLang.Skip)<=20/\YF(panLang.Skip:prog 64)<=20/\YF(panLang.Return(Var Local(strlit "nd")):prog 64)<=20/\YF(Seq to_second node_bind)<=20.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma sizes:keep_fee<=lean_rate/\decode_fee<=lean_rate*31/\znode+200<=lean_rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque node_body evaluate Yi source_work fixed op_rows op_loops Yzi walk known Yb8 keep_hash to_first to_second to_args1 to_args2 to_args3 lookup_shape.
Section Row.
Context {F:Type} (root:prog 64) (start:state 64 F).
Implicit Types s t u z:state 64 F.
Lemma keep_takes s t r:mapped s ->has_heap s ->evaluate(keep_hash,s)=(r,t) ->alive r=true ->r=None \/(exists v,r=Some(panSem.Return v)) \/r=Some panSem.Break \/r=Some panSem.Continue ->room t+32<=room s/\has_heap t.
Proof.
intros M H E A Kind;pose proof(QdVX.Yl7V(F:=F) (strlit "h")One(n2w 32)keep_rest(proj1 keep_floor))as T.
rewrite<-keep_shape in T.
assert(S:settles r=true)by(destruct Kind as[->|[(v& ->)|[-> | ->]]];reflexivity).
destruct(T s t r M H E S)as(X&Y);change(w2n(n2w 32:word 64)+0)with 32 in X;exact(conj X Y).
Qed.
Lemma keep_rich s:reached root start keep_hash s ->mapped s ->has_heap s ->forall r t k,evaluate(keep_hash,s)=(r,t) ->r<>Some TimeOut ->source_work YF keep_hash s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+lean_rate*room s/\has_heap t.
Proof.
intros Site M H r t k E Nt W A.
assert(Q:room t+32<=room s/\has_heap t).
{ refine(keep_takes s t r M H E A _).
destruct r as[[]|];try discriminate A;eauto.
cbn[alive]in A;destruct(YdD m evm_tag)as[->|];[|discriminate A].
destruct(@QaAE.YDd evm_tag grow_calls(@grow_calls_free)F keep_hash keep_calls s t _(proj1 M)E). }
destruct Q as(X&Y);split;[|exact Y].
pose proof(proj1(YPl(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []keep_hash keep_fee s keep_checked Site M(knows_none F s))r t k E Nt W)as B.
nia.
Qed.
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Lemma return_alive s e:has_heap s ->YcR lean_rate s(panLang.Return e) (YF(panLang.Return e:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|injection E as<- <-;discriminate A].
destruct(_<=? _)in E;injection E as<- <-;[|discriminate A];split;[change(room(empty_locals s))with(room s);lia|exact H].
Qed.
Lemma skip_alive s:has_heap s ->YcR lean_rate s panLang.Skip(YF(panLang.Skip:prog 64)).
Proof.
intros H r t k E Nt W A;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[lia|exact H].
Qed.
Lemma guard_value s w:FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->eval s hash_guard=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro L;unfold hash_guard;cbn[eval];rewrite L;cbn;unfold asm.word_cmp;destruct(bool_decide(w=n2w 0))eqn:Z;cbn; (destruct(bool_decide _)eqn:Z2;first[reflexivity|exfalso;first[apply bool_decide_spec in Z|idtac];first[apply bool_decide_spec in Z2|idtac];first[congruence| (pose proof(proj2(bool_decide_spec _)Z)as X;congruence)|(pose proof(proj2(bool_decide_spec _)Z2)as X;congruence)]]).
Qed.
Lemma after_zero s:has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord(n2w 0)) ->YcR lean_rate s after_node 80.
Proof.
intros H L;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
refine(YjG lean_rate s _ _ _(Ykc lean_rate s _ _ _ _(YkZ3 lean_rate s _ _ _(YF(panLang.Skip:prog 64))_) (fun u _ Hu=>return_alive u _ Hu))_);[|lia].
intros w V;rewrite(guard_value s _ L),(proj2(bool_decide_spec _)eq_refl)in V;injection V as<-;rewrite(proj2(bool_decide_spec _)eq_refl);exact(skip_alive s H).
Qed.
Lemma seq_split s(p q:prog 64)r t k:evaluate(Seq p q,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Seq p q)s=Some k ->exists o u j,evaluate(p,s)=(o,u) /\source_work YF p s=Some j/\ (((exists o1,o=Some o1) /\r=o/\t=u/\k=1+j) \/(o=None/\exists i,evaluate(q,u)=(r,t) /\source_work YF q u=Some i/\k=1+(j+i))).
Proof.
intros E Nt W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:Ei;rewrite<-?YaW in W;destruct(YaD YF p s)as[j Jq];rewrite Jq in W.
exists o,u,j;split;[reflexivity|split;[exact Jq|]];destruct o as[o|].
- left;injection E as<- <-;split;[eexists;reflexivity|split;[reflexivity|split;[reflexivity|injection W as X;exact(eq_sym X)]]].
- right;split;[reflexivity|];destruct(YaD YF q u)as[i Iw];rewrite Iw in W;exists i;split;[exact E|split;[exact Iw|injection W as X;exact(eq_sym X)]].
Qed.
Lemma if_split s e c(p q:prog 64)r t k:eval s e=Some(ValWord c) ->c<>n2w 0 ->evaluate(If e p q,s)=(r,t) ->source_work YF(If e p q)s=Some k ->evaluate(p,s)=(r,t) /\exists h,source_work YF p s=Some h/\k=YF(If e p q)+h.
Proof.
intros V Nc E W;rewrite YaW in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
rewrite<-?YaW in W;destruct(bool_decide(c=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|unfold ValWord in E,W;cbn beta iota in E,W;rewrite Z in E,W;cbn[negb]in E,W].
split;[exact E|];destruct(YaD YF p s)as[h Hw];rewrite Hw in W;exists h;split;[exact Hw|injection W as X;exact(eq_sym X)].
Qed.
  Lemma after_rich s w:reached root start after_node s ->mapped s ->has_heap s ->FLOOKUP(locals s) (strlit "nd")=Some(ValWord w) ->w<>n2w 0 ->forall r t k,evaluate(after_node,s)=(r,t) ->r<>Some TimeOut ->source_work YF after_node s=Some k ->alive r=true ->k+lean_rate*room t+lean_rate*32<=keep_fee+60+lean_rate*room s/\has_heap t.
Proof.
intros Site M H L Nz r t k E Nt W A;pose proof steps_fit as(_&_&_&_&S1&S2&S3&_).
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(Vc:exists c,eval s hash_guard=Some(ValWord c) /\c<>n2w 0).
{ eexists;split;[rewrite(guard_value s w L),Z;reflexivity|intro X;apply(f_equal w2n)in X;vm_compute in X;discriminate X]. }
destruct Vc as(c&V&Nc).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ s)) (branch_run _ _ _ s _ V))as Kr;destruct(bool_decide(c=n2w 0))eqn:Z1 in Kr;[apply bool_decide_spec in Z1;contradiction|cbn[negb]in Kr].
destruct(seq_split s _ _ r t k E Nt W)as(o&u&j&Ei&Jq&Rest).
destruct(if_split s _ c _ _ o u j V Nc Ei Jq)as(Ek&h&Hw&Qj).
destruct Rest as[(_& -> & -> &Qk)|(-> &i&Eq&Iw&Qk)].
- destruct(keep_rich s Kr M H o u h Ek Nt Hw A)as(X&Y);split;[lia|exact Y].
- destruct(keep_rich s Kr M H None u h Ek ltac:(discriminate)Hw eq_refl)as(X&Y).
destruct(return_alive u _ Y r t i Eq Nt Iw A)as(X1&Y1);split;[lia|exact Y1].
Qed.
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->YcR lean_rate s node_bind(znode+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_&_&S1&_);pose proof sizes as(K1&K2&K3).
unfold node_bind in E,W,S1,Site;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate A].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate A].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s node_name to_args3 body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
pose proof L as L0;rewrite(proj1 M)in L0;unfold lookup_code in L0.
destruct(FLOOKUP Yi node_name)as[[ps[b sh]]|]eqn:D;[|discriminate L0];destruct(andb _ _)eqn:Cc in L0;[|discriminate L0];injection L0 as Eb El Er.
apply andb_true_iff in Cc as[_ Shs];apply bool_decide_spec in Shs.
assert(Nb:body=node_body)by(rewrite<-Eb;transitivity(body_of(FLOOKUP Yi node_name));[rewrite D;reflexivity|exact node_decl]).
assert(Dear:YcR lean_rate(set_locals ls(dec_clock s))body decode_fee).
{ pose proof(YH1 _ _ _ _(decode_holds root start Hot))as Ra;unfold decode_row in Ra;cbn[fst snd]in Ra.
subst b;refine(YkZ1 _ _ _ _(QdpR.hot_rate_lift root start body decode_fee _ _(set_locals ls(dec_clock s))_ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some(panSem.Return v) ->zeroish v ->j<=znode).
{ intros v ->Zv;subst b.
refine(proj2(YlHZ ps body sh D vs(set_locals ls(dec_clock s))_ z j M(eq_sym El)_ Bd Good J)znode v eq_refl eq_refl Zv).
clear -Shs;induction Shs;constructor;assumption. }
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;discriminate A].
- destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate A].
apply Bool.andb_true_iff in Sh as[Q1 Q2];apply bool_decide_spec in Q1;apply bool_decide_spec in Q2.
destruct(Dear _ _ _ Bd Good J eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Rz:room z<=room s).
{ refine(proj1(QcL.YeC body(set_locals ls(dec_clock s))z _ _ M H Bd eq_refl));rewrite Nb;exact(node_checks). }
lazymatch type of W with context[source_work _ after_node ?entry] =>set(en:=entry)in*end.
destruct(YaD YF after_node en)as[h Hw];rewrite Hw in W.
destruct(evaluate(after_node,en))as[o2 y]eqn:Qe;injection E as<- <-.
assert(Rn:reached root start after_node en)by(refine(reached_child _ _ _ _ _ _ Site _);eapply continuation_run;eassumption).
assert(Qk:YF(DecCall(strlit "nd")One node_name to_args3 after_node)+(j+h)=k)by(injection W as X0;exact X0).
destruct v as[[w]| |];try discriminate Q1.
assert(Ln:FLOOKUP(locals en) (strlit "nd")=Some(ValWord w))by(exact(YlHK(set_locals(locals s)z) (strlit "nd") (ValWord w))).
change(room en)with(room z)in*.
lazymatch goal with|-_+_*room ?w<=_/\_=>change(room w)with(room y)end.
destruct(classic(w=n2w 0))as[->|Nz].
+pose proof(Cheap _ eq_refl(or_introl eq_refl))as Cj;destruct(after_zero en Y Ln o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 Cj X2 Rz;nia|exact Y2].
+destruct(after_rich en w Rn Mz Y Ln Nz o2 y h Qe Nt Hw A)as(X2&Y2);change(room en)with(room z)in X2.
split;[clear -Qk S1 X X2 K1 K2;nia|exact Y2].
- exfalso;injection E as<- <-;cbn[alive]in A;destruct(YdD eid evm_tag)as[->|];[|discriminate A].
subst b;exact(Qdbz.called_quiet _ _ _ _ _ z exn Qdbz.YlHa D(M:mapped(set_locals ls(dec_clock s)))Bd).
Qed.
Lemma small_alive s p:(match small_quote p with Some n=>n<=?100|None=>false end)=true ->reached root start p s ->mapped s ->has_heap s ->YcR lean_rate s p 100.
Proof.
intros Q Re M H;destruct(small_quote p)as[n|]eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(YPl(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []p n s Sq Re M(knows_none F s))as(B&Fl).
exact(YjG lean_rate s p _ _(Yst lean_rate s p n Fl M H B)Q).
Qed.
Lemma low_call s f args body ls rt n:YaN(fst fixed)f=Some n ->mapped s ->QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body n.
Proof.
intros Q M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _);[|discriminate L];injection L as<- <- <-.
exact(proj1(fixed_good F)f _ _ _ _ D Q(set_locals _(dec_clock s))r t k M E Nt W).
Qed.
Theorem decode_alive:Ybx lean_rate root start(to_name,([top;top],to_fee)).
Proof.
intros ps body sh D s vs Site M H _ _ _;cbn[fst snd]in*.
assert(Eb:body=to_body)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
pose proof steps_fit as(S0&S1&_&_&_&_&_&S2);rewrite to_shape in Site,S0|-*.
refine(YjG lean_rate s _ _ _(YEE lean_rate 0 s _ _ _ _ _ memeq_fee(1+(100+(20+(nodedb_fee+(1+(100+(znode+100)))-lean_rate*0))))M H(fun body ls rt En=>low_call s _ _ body ls rt _(proj1 lows_checked)M En) (proj1(proj2 keep_floor))_ _)_).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(Ykc lean_rate en _ _ _ _(small_alive en to_first(proj1 small_checked) (reached_child _ _ _ _ _ _ Ren(seq_left_run _ _ en))Me He)_).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren(seq_right_run _ _ en u Eu))as Ru;pose proof(YI _ _ _ _ Eu Me)as Mu.
refine(YjG lean_rate u _ _ _(YEE lean_rate 0 u _ _ _ _ _ nodedb_fee(1+(100+(znode+100)))Mu Hu(fun body ls rt En=>low_call u _ _ body ls rt _(proj2 lows_checked)Mu En) (proj2(proj2 keep_floor))_ _)_).
+intros;lia.
+intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(Ykc lean_rate e2 _ _ _ _(small_alive e2 to_second(proj2 small_checked) (reached_child _ _ _ _ _ _ R2(seq_left_run _ _ e2))M2 H2)_).
intros u2 E2 Hu2;exact(node_alive u2(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ e2 u2 E2)) (YI _ _ _ _ E2 M2)Hu2).
+clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+znode<=to_fee)by(vm_compute;discriminate);lia.
Qed.
End Row.
End QdpZ.
Module Qdpa.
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
Import Qg1 QaA Qap QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN Qap QaA Qa6 QuP QbY Qab.
Import QMN QM0.
Import QBj QdpS QdW Qf5 QcL QJl Qdbi Qq0 Qdbn.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QN Qbu QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qbu Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL.
Import QI3 Qfg QOK Qdbi Qdbs QdpS.
Import Qdbn QO8 Qvd Qii QnI.
Import Base.
Import Qbu Qap QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QdpW.
Import QdpX.
Import QdpW Q0L Q0S Q2B Q2K QdpY.
Import Qkr QdpY Qdbi.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition count_new:N:=Eval vm_compute in QdZV.count_steps QsF.Yhb.
Definition item_new:N:=Eval vm_compute in Qdbx.item_cost.
Definition fully_new:N:=Eval vm_compute in Qdbx.decode_cost.
Definition lookup_new:N:=Eval vm_compute in Q87.trie_lookup_price.
  Definition leaf_new:N:=QdZU.leaf_steps.
Lemma leaf_new_price F:@Yb9 F YF(Yh guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdZU.YlEM F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Definition more_extras:=List.app extras decoder_rows.
Definition exit_given:=List.app more_extras[(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given(strlit "state_restore",0)].
  Definition fast_fee_of:=match grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:Yei(grow lean_rate(op_rows more_extras)op_loops 100%nat[] (Yh guestFn_ws_get_account_optional))fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:YbU:=(strlit "ws_get_account_optional",([top],fast_fee)).
Eval vm_compute in(leaf_new,fast_fee).
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(Ya9 root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(Yeq root start "ws_account_leaf" _ leaf_new _(YdP _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(Yeq root start "trie_lookup" _ lookup_new _(YdP _ _ _ _(Q87.trie_lookup_work F)));vm_compute;reflexivity.
- refine(Yeq root start "rlp_list_count" _ count_new _(YdP _ _ _ _(Qdbx.count_price F)));vm_compute;reflexivity.
- refine(Yeq root start "rlp_item" _ item_new _(YdP _ _ _ _(Qdbx.item_price F)));vm_compute;reflexivity.
- refine(Yeq root start "rlp_decode_fully" _ fully_new _(YdP _ _ _ _(Qdbx.decode_price F)));vm_compute;reflexivity.
Qed.
Lemma more_given:List.Forall(Ya9 root start)extras ->List.Forall(Ya9 root start)more_extras.
Proof. intro G;unfold more_extras;apply List.Forall_app;split;[exact G|exact decoder_given]. Qed.
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Lemma ws_holds:Ycq lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start)100%nat _[]_ s(YeG _ _ fast_fee_ok)R M H(knows_none F s)).
Qed.
End Rows.
End Qdpa.
Module Qdpb.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP Qbd QbY Qab.
Import QMm Qu4 QtJ.
Import QdW Qf5 QcL QDP QGX QJl Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ Qbd FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL QfM Ql7.
Import QtJ QGY QI3 Qfg QfM Qu4 QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QdpW.
Import QdpX.
Import QdpW Q0L Q0S Q2B Q2K QdpY.
Import Qkr QmN QAb QdpY.
Import Qdbi QdcK Qdpa.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition later_names:=List.filter(fun a=>negb(YeA(fst a) (strlit "decode_witness_to_mpt")))late_names.
Definition to_row:YbU:=(QdpZ.to_name,([top;top],QdpZ.to_fee)).
Definition few_paid T X:=Yff lean_rate T X 200 late_names(ws_row::Yff lean_rate T X 200 tab_names[Yeu few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Lemma few_paid_hold:List.Forall(Ycq lean_rate root start) (few_paid(op_rows more_extras)op_loops).
Proof.
unfold few_paid;apply Ynw;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact(ws_holds root start Given)|]].
apply Ynw;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact(decode_holds root start Hot)|constructor]]].
Qed.
End Paid.
Definition low_base T X P:=fold_live lean_rate T X P 200 later_names(to_row::ws_row::YgQ lean_rate T X P 200 tab_names((strlit "htab_grow",([top],0))::P)).
Definition low_mid T X P:=fold_live lean_rate T X P 200 YOw(low_base T X P).
Definition low_high T X P:=fold_live lean_rate T X P 200 YFc(low_mid T X P).
Definition low_exit T X P:=fold_live lean_rate T X P 200 YNm(low_base T X P).
Definition low_arm T X P R a:=lwalk lean_rate T X P R 200[(strlit "op",a)]dispatcher.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Lemma low_base_hold P:List.Forall(Ya9 root start)P ->List.Forall(Ybx lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(QdpZ.decode_alive root start Hot)|constructor;[exact(YH1 _ _ _ _(ws_holds root start Given))|]]].
apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YH1 _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Ybx lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Ybx lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End Qdpb.
Module Qdpc.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import Qc6 Qyh QJ QY QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import Qc6 QdW Qf5 QcL QGX QJl Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu Qc6 QcL QfM Ql7.
Import Qka QtJ QI3 Qfg QfM QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QdpW.
Import QdpX.
Import QdpW Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qdbi QdcK Qdpa.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdpb QnM Qnr QTw.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition set_only_row:YbU:=(strlit "htab_set",([top;top;top],Yo2)).
Definition set_plan:list(mlstring*list rng):=[(strlit "get_code",[top;top]);(strlit "warm_address",[top])].
Definition set_table T X P:=fold_live lean_rate T X P 200 set_plan(set_only_row::low_high T X P).
Definition fee_or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition set_fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in(fee_or_zero(QiX.Ybu R(strlit "get_code") [top;top]),fee_or_zero(QiX.Ybu R(strlit "warm_address") [top]), (fee_or_zero(QiX.Ybu(low_high T X P) (strlit "get_code") [top;top]),fee_or_zero(QiX.Ybu(low_high T X P) (strlit "warm_address") [top])))).
Print set_fees.
Definition set_rows:list YbU:=Eval vm_compute in[(strlit "get_code",([top;top],fst(fst set_fees)));(strlit "warm_address",([top],snd(fst set_fees)))].
Definition same_rngs(a b:list rng):bool:=Nat.eqb(List.length a) (List.length b) &&List.forallb(fun p:rng*rng=>(fst(fst p)=?fst(snd p)) &&(snd(fst p)=?snd(snd p))) (List.combine a b).
Definition row_in(R:list YbU) (r:YbU):bool:=List.existsb(fun a:YbU=>YeA(fst a) (fst r) &&(same_rngs(fst(snd a)) (fst(snd r)) &&(snd(snd a)=?snd(snd r))))R.
Lemma same_rngs_eq a b:same_rngs a b=true ->a=b.
Proof.
unfold same_rngs;intro H;apply andb_true_iff in H as[L E];apply Nat.eqb_eq in L.
revert b L E;induction a as[|[x y]a IH];intros[|[z w]b]L E;try discriminate L;[reflexivity|].
cbn[List.combine List.forallb fst snd]in E;apply andb_true_iff in E as[E1 E2];apply andb_true_iff in E1 as[E1 E3].
apply N.eqb_eq in E1,E3;subst;f_equal;apply IH;[injection L as L;exact L|exact E2].
Qed.
Lemma row_in_in R r:row_in R r=true ->List.In r R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);destruct r as[f[k n]];cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(YdD g f)as[->|];[|discriminate E1];apply same_rngs_eq in E2;apply N.eqb_eq in E3;subst;exact I.
Qed.
Lemma set_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in List.forallb(row_in R)set_rows)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma set_row_holds:(forall u,reached root start setb u ->QWO.set_ok u) ->Ybx lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(Ykbq lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma set_table_hold:(forall u,reached root start setb u ->QWO.set_ok u) ->List.Forall(Ybx lean_rate root start) (set_table T op_loops P).
Proof.
intro Ok;unfold set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(set_row_holds Ok)|exact(low_high_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->Q4b.YjK root start ->List.Forall(Ybx lean_rate root start)set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(row_in_in _ _(proj1(List.forallb_forall _ _)set_checked a Ia))as Ra;cbv zeta beta in Ra.
intros ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code \/body=Yh guestFn_warm_address).
{ destruct Ia as[<-|[<-|[]]];cbn[fst]in D.
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "get_code")=Some(ps0,(Yh guestFn_get_code,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);left;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p|None=>body end) (eq_trans(eq_sym D)Dg)).
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "warm_address")=Some(ps0,(Yh guestFn_warm_address,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);right;exact(f_equal(fun v=>match v with Some(_, (p,_))=>p|None=>body end) (eq_trans(eq_sym D)Dg)). }
refine(proj1(List.Forall_forall _ _)(set_table_hold body s _ _ _(fun u Ru=>Rd body s u Eb At Ru))a Ra ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
End Qdpc.
Module Qdpd.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QDP QGX QJl Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QlF QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL QfM Ql7.
Import QtJ QI3 Qfg QfM QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QdpW.
Import QdpX.
Import QdpW Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qdbi QdcK Qdpa.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdpb QTw QnM Qim.
Import Qdpc.
  Definition gao:=strlit "get_account_optional".
Definition call_names:list mlstring:=List.map strlit["get_account";"is_account_alive";"ext_code_of";"calculate_delegation_cost";"increment_nonce";"move_ether";"frame_prologue";"frame_start";"start_child";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition op_names:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition call_plan:=Eval vm_compute in List.filter(fun a:mlstring*list rng=>List.existsb(YeA(fst a))call_names) (List.app later_names(List.app YOw YFc)).
Definition read_rows T X P:=fold_live lean_rate T X P 200[(strlit "htab_get",[top;top])] (low_high T X P).
Definition or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition read_fees T X P R:=(or_zero(QiX.Ybu R(strlit "htab_get") [top;top]),or_zero(lwalk lean_rate T X P R 200[]YlJp),or_zero(lwalk lean_rate T X P R 200[]Yz0),or_zero(lwalk lean_rate T X P R 200[]Yhj),or_zero(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))).
Definition fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in read_fees T X P(read_rows T X P)).
Definition get_fee:=Eval vm_compute in fst(fst(fst(fst fees))).
Definition zero_fee:=Eval vm_compute in snd(fst(fst(fst fees))).
Definition test_fee:=Eval vm_compute in snd(fst(fst fees)).
Definition witness_fee:=Eval vm_compute in snd(fst fees).
Definition back_fee:=Eval vm_compute in snd fees.
Lemma fees_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_rows T X P in Yei(QiX.Ybu R(strlit "htab_get") [top;top])get_fee&&(Yei(lwalk lean_rate T X P R 200[]YlJp)zero_fee&&(Yei(lwalk lean_rate T X P R 200[]Yz0)test_fee&& (Yei(lwalk lean_rate T X P R 200[]Yhj)witness_fee&&Yei(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))back_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma five a b c d e:a&&(b&&(c&&(d&&e)))=true ->a=true/\b=true/\c=true/\d=true/\e=true.
Proof. destruct a,b,c,d,e;cbn;intro H;try discriminate H;auto 6. Qed.
Definition ready_fee:N:=Eval vm_compute in YpP zero_fee test_fee witness_fee back_fee.
Lemma ready_fee_is:YpP zero_fee test_fee witness_fee back_fee=ready_fee.
Proof. vm_compute;reflexivity. Qed.
Print ready_fee.
Definition call_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],ready_fee))::read_rows T X P).
Definition set_ops:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall"].
Definition set_call_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],ready_fee))::read_rows T X P)).
Definition plain_fee(R:list YbU)f:N:=or_zero(QiX.Ybu R f[]).
Definition call_rows:list YbU:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(YeA f)set_ops then Q else R)f)))op_names).
Print call_rows.
Definition has_row(R:list YbU)f n:bool:=List.existsb(fun a:YbU=>YeA(fst a)f&&(match fst(snd a)with[]=>true|_=>false end&&(snd(snd a)=?n)))R.
Lemma has_row_in R f n:has_row R f n=true ->List.In(f,([],n))R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(YdD g f)as[->|];[|discriminate E1];destruct l;[|discriminate E2];apply N.eqb_eq in E3;subst m;exact I.
Qed.
Lemma call_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.forallb(fun a:YbU=>List.existsb(YeA(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(YeA(fst a))set_ops then Q else R) (fst a) (snd(snd a))))call_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid set_rows YpP ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_rows_hold:List.Forall(Ybx lean_rate root start) (read_rows T op_loops P).
Proof. unfold read_rows;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_high_hold root start Given Pre Hot)]. Qed.
Lemma account_row:Ytv root start ->Ybx lean_rate root start(gao,([top],ready_fee)).
Proof.
intros Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K).
destruct(five _ _ _ _ _ fees_checked)as(Q1&Q2&Q3&Q4&Q5).
rewrite<-ready_fee_is.
exact(YlJw lean_rate ltac:(vm_compute;discriminate)root start bs pl rows n bo arr tx log builder msg fence first key T op_loops P(read_rows T op_loops P) (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot)read_rows_hold zero_fee(YeG _ _ Q2)test_fee witness_fee back_fee(YeG _ _ Q3) (YeG _ _ Q4) (YeG _ _ Q5)s K At M H).
Qed.
Lemma call_table_hold:Ytv root start ->List.Forall(Ybx lean_rate root start) (call_table T op_loops P).
Proof.
intro Rd;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(account_row Rd)|exact read_rows_hold].
Qed.
End Under.
End Qdpd.
Module Qdpe.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7 Qak.
Import Qgr QlF QAQ QaR QbY QY.
Import Qc6 QJ QY QyV QfM.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import Qka QU QMm QtJ.
Import Qc6 QdW Qf5 QcL QGX QJl Qn9 Qx8 Qdbi Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QlF QaS QJ QY Qe3 Qap QhC QaR Qo8 Qag Qc6 Qm1 Qav.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY Qav Qag QaS.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker Qae.
Import Basic.
Import Qak Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QAD QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QY QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr QFu Qa3 QG8 QIE QKb QkB Qki QEt Qdu Qc6 QcL QfM QJ1 QLh Qsk Qtw.
Import Qsk Qtw Qn9 Qka QtJ QI3 QNJ Qfg Qak QfM QOK Qdbi.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QdpW.
Import QdpX.
Import QdpW Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qdbi QdcK Qdpa Qdpb QTw QnM Qim.
Import Qdpc.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QKp QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qae Qak Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz Qan Qae QQ.
Import Parameters.
Import HostMemory.
Import QcQ Qat QT QU QQ QjH QJ QgS Qab QnN QN QaT QaL Qau Qkr QmN Qo9 Qae QTw QWX QW2 QAb Qnr QiX Qfc QdP Qak QwM.
Import QcK Qav QW5 Qra QCL Qxg QaC Qar Qag QnM Qdpd QQz Qdc2 QyJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live.
  Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition leaf_name:=strlit "ws_account_leaf".
Definition witness_new T X P:=fold_live lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] ((leaf_name,([top],leaf_price))::read_rows T X P).
Definition slab_fee:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in or_zero(lwalk lean_rate T X P(witness_new T X P)200[]Yhj)).
Lemma slab_fee_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in Yei(lwalk lean_rate T X P(witness_new T X P)200[]Yhj)slab_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition start_step(l:list funname):list funname:=List.map fst(List.filter(fun it=>negb(List.forallb(fun k=>keeps_key k(fun f=>negb(in_list l f))(fst(snd(snd it))))Ymp))(functions guestAst)).
Definition start_writers:list funname:=Eval vm_compute in Nat.iter 12 start_step[].
Print start_writers.
Definition past_start(f:funname):bool:=negb(in_list start_writers f).
Lemma pins_closed:List.forallb(fun k=>List.forallb(entry_ok k past_start)(functions guestAst))Ymp=true.
Proof. vm_compute;reflexivity. Qed.
Lemma keys_run {F} (p:prog 64) (x y:state 64 F)r:code x=Yi ->List.forallb(fun k=>keeps_key k past_start p)Ymp=true ->evaluate(p,x)=(r,y) ->forall k,List.In k Ymp ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Proof.
intros Cx Ok E k I;pose proof(proj1(List.forallb_forall _ _)Ok k I)as Kp.
exact(Yap k past_start(proj1(List.forallb_forall _ _)pins_closed k I)(p,x)Cx Kp _ _ E).
Qed.
  Definition leaf_mark(p:prog 64):bool:=Ylo p leafb.
Definition leaf_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[leaf_name].
Definition leaf_safe f:=negb(in_list leaf_users f).
Lemma leaf_closed:forallb(YaG leaf_mark leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition ask_body:prog 64:=Yh guestFn_ws_get_account_optional.
Definition ask_rest:prog 64:=match ask_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma ask_shape:ask_body=DecCall(strlit "leaf")(Comb[One;One;One])leaf_name[Var Local(strlit "addr")]ask_rest/\ excludes_site leaf_mark leaf_safe ask_rest=true/\leaf_mark ask_body=false/\leaf_mark Yhj=false/\ excludes_site leaf_mark leaf_safe(panLang.Return(Var Local(strlit "a")))=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma leaf_root:forallb(YaG leaf_mark(in_list(Yob leafb)))(functions guestAst)=true/\ forallb(excludes_site leaf_mark(in_list(Yob leafb)))(YFZ leafb)=true/\forallb(in_list(Yob leafb))(ep_callees leafb)=true/\leaf_mark leafb=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma marks_keep:List.forallb(fun k=>keeps_key k past_start(mark_at "ts" 8))Ymp=true/\ List.forallb(fun k=>keeps_key k past_start(Yh guestFn_record_pre_state_read))Ymp=true.
Proof. split;vm_compute;reflexivity. Qed.
Section Read.
Context {F:Type}.
Local Abbreviation C:=lean_rate.
Lemma Rate:12<=C.
Proof. vm_compute;discriminate. Qed.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first key:word 64.
Local Abbreviation marks:=(@QnM.marks F bs pl rows n bo arr tx log builder msg fence first key).
Local Abbreviation get_fee:=QdUn.get_60.
Variables ws child nib:word 64.
Variable kinds:word 64 ->trie_block_kind.
Variable live:word 64 ->Prop.
Local Abbreviation slab:=(fun x:state 64 F=>slab_forest x ws bs child nib kinds live).
Variables(root:prog 64)(start:state 64 F).
Lemma get_frame_passes i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->Yl en=Yl s ->reached root start q en ->mapped en ->has_heap en ->YcR C en q b) ->YcR C s(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)(YF(DecCall(strlit "w")sh(strlit "htab_get")(YrF d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply Yxy;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlJl bs pl rows n bo arr tx log builder msg fence first d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(Y4q d))=Some(ValWord(Y2q bs tx d)))by(destruct(YlJk bs pl rows n bo arr tx log builder msg fence first key i s K);destruct d;assumption).
pose proof(Y8r s(strlit(Y4q d)) (Y2q bs tx d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold YrF in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yl en=Yl s)by reflexivity.
refine(QdUn.YW0 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yzp s en hp row E Ready).
- intros en Cr Me He Keep;assert(Fr:Yl en=Yl s).
2:{ refine(Q en(marks_frame bs pl rows n bo arr tx log builder msg fence first key i s en K Fr _)Fr(reached_child _ _ _ _ _ _ At Cr)Me He).
unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K)). }
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(YwX st u v(proj1 M)E)end.
Qed.
  Lemma region_low(x:state 64 F)a:Yam x bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n ws ->w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88) /\YA(n2w 88)(w2n bs+80-88)a.
Proof.
intros _ Low L U;split;[left;left;right;right;right;right;right;split;reflexivity|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Low;lia.
Qed.
Lemma slab_frame(x y:state 64 F):slab x ->Yl y=Yl x ->slab y.
Proof.
intros S E;refine(slab_move x y _ _ _ _ _ _ S(fun k _=>f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E)(fun a _ _=>f_equal(fun st:state 64 F=>memory st a)E)).
Qed.
Lemma kept_slab(x y:state 64 F):globals y=globals x \/(forall k,List.In k Ymp ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Yam x bs pl rows n bo arr tx log builder msg fence first -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory y a=memory x a) ->slab x ->slab y.
Proof.
intros G Tb Keep Sl;pose proof Sl as(_&_&_&_&_&_&_&_&_&_&Fr&_).
refine(slab_move x y _ _ _ _ _ _ Sl _ _).
- destruct G as[G|G];[intros k _;now rewrite G|exact G].
- intros a L U;destruct(region_low x a Tb Fr L U)as(R&Cell);exact(Keep _ _ a R Cell).
Qed.
Lemma transaction_slab(x y:state 64 F):Yam x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Ya x(strlit "addr")key ->evaluate(mark_at "ts" 8,x)=(None,y) ->slab x ->slab y.
Proof.
intros Tb M A E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj1 marks_keep)E))Tb _ Sl).
exact(YfXp x y bs tx msg fence first _(Build_record_table 8 20 24 32)"addr" key Tb(or_introl eq_refl)M A E).
Qed.
Lemma block_slab(x y:state 64 F)rv:Yam x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return rv),y) ->slab x ->slab y.
Proof.
intros Tb M E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj2 marks_keep)E))Tb _ Sl).
exact(YfXq x y bs tx msg fence first _ rv Tb M E).
Qed.
Local Abbreviation deep:=(fun x:state 64 F=>YaK(w2n bs)(globals x)).
Lemma one_shot f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof. exact(one_argument key f body0 s body ls rt). Qed.
Lemma leaf_entry(u s:state 64 F):mapped u ->Ya u(strlit "addr")key ->reached Yhj u leafb s ->Yl s=Yl u/\Ya s(strlit "addr")key.
Proof.
intros M A At;destruct ask_shape as(Sh&Ex1&N1&N2&Ex2);destruct leaf_root as(L1&L2&L3&L4).
destruct(Qjl.step_call _ _ _ _ _ _ leaf_mark leafb s N2 L4 At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Cm.
pose proof(Qav.YaS _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals u)m))=Yi)Ex2 In)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot(strlit "ws_get_account_optional") (ask_body,One)u b ls rt ltac:(vm_compute;reflexivity)M A En)as(-> &Ax);cbn[fst]in In.
set(x:=set_locals ls(dec_clock u))in*.
assert(Mx:mapped x)by exact M.
rewrite Sh in In,N1.
destruct(Qjl.step_call _ _ _ _ _ _ leaf_mark leafb s N1 L4 In)as[(b&l1&r1&En1&In1)|(b&l1&r1&val&m&En1&Run&_&_&In1)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mx))as Cm.
pose proof(Qav.YaS _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals x)m))=Yi)Ex1 In1)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot leaf_name(leafb,Comb[One;One;One])x b l1 r1 ltac:(vm_compute;reflexivity)Mx Ax En1)as(-> &Ay);cbn[fst]in In1.
destruct(Ypx(Yob leafb)leafb _ leafb s L1 L2 L3(proj1 Mx:code(set_locals l1(dec_clock x))=Yi)In1 L4)as(_& ->).
split;[reflexivity|exact Ay].
Qed.
Lemma leaf_row(u:state 64 F):mapped u ->Ya u(strlit "addr")key ->slab u ->deep u ->Ybx C Yhj u(leaf_name,([top],leaf_price)).
Proof.
intros M A Sl(hp&Hp&Lo&Hi)ps body sh D s vs At Ms Hs _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi leaf_name=Some([(strlit "addr",One)],(leafb,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(leaf_entry u s M A At)as(Fr&As).
refine(Yst C s leafb leaf_price ltac:(vm_compute;reflexivity)Ms Hs _).
refine(leaf_forest_work s ws bs child nib kinds live hp key Ms(slab_frame u s Sl Fr)As _ Lo Hi).
unfold Yn;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))Fr:FLOOKUP(globals s)(strlit "heap_ptr")=_);exact Hp.
Qed.
Lemma record_step(en u:state 64 F)i:marks i en ->mapped en ->slab en ->evaluate(record_call,en)=(None,u) ->slab u/\deep u/\Ya u(strlit "addr")key.
Proof.
intros(Tb&Ph&A)M Sl E.
pose proof Tb as(hp&_&_&_&H&_&Lim&B1&B2&B3&B4&B5&_).
destruct(QiQ.call_none _ _ _ _ E)as(b&ls&rt&v&z&En&Run& ->).
destruct(one_shot(strlit "record_pre_state_read") (record_body,One)en b ls rt ltac:(vm_compute;reflexivity)M A En)as(Eb&_);cbn[fst]in Eb;subst b.
split;[|split;[|exact A]].
- refine(slab_frame z(set_locals(locals en)z)_ eq_refl).
refine(block_slab(set_locals ls(dec_clock en))z v _ M Run(slab_frame en _ Sl eq_refl)).
exact(Ycr en(set_locals ls(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tb).
- refine(YNG record_call en _(w2n bs)None(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)_ E I).
exists hp;split;[exact H|lia].
Qed.
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start Yhj u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->YcR C u Yhj slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(Ya9 Yhj u)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Ycq lean_rate Yhj u(Yeu few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:Ycu QdpN.witness_rate Yhj u(QfM.Ybu QdpQ.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold Yhj u more_extras G2)as Ts.
pose proof(few_paid_hold Yhj u G2 P2 H2)as Ps.
refine(walk_alive C Yhj u T X P(witness_new T X P)Ts(op_loops_hold Yhj u)Ps _ Yhj slab_fee u(YeG _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply fold_live_ok;[exact Ts|apply op_loops_hold|exact Ps|constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold Yhj u G2 P2 H2)]].
Qed.
Lemma slab_lookup i d q b(s:state 64 F):marks(Some i)s ->slab s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d) (Seq Yz0 q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->slab en ->reached root start q en ->mapped en ->has_heap en ->YcR C en q b) ->YcR C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d) (Seq Yz0 q))) (1+(mark_fee+(YF(DecCall(strlit "w")pair_shape(strlit "htab_get")(YrF d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K Sl At M H Q;destruct(five _ _ _ _ _ fees_checked)as(_&_&Q3&_&_).
apply Ykc;[exact(YlJo C Rate bs pl rows n bo arr tx log builder msg fence first key _ s K M H)|].
intros u E Hu;pose proof(YlJn C Rate bs pl rows n bo arr tx log builder msg fence first key i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
pose proof(transaction_slab s u(proj1 K)M(proj2(proj2 K))E Sl)as Su.
refine(get_frame_passes(after i)pair_shape d(Seq Yz0 q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Fr Ae Me He;apply Ykc.
{ exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ en(YeG _ _ Q3) (reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(slab_frame u en Su Fr) (reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Lemma pre_state_slab(s:state 64 F):marks(Some false)s ->slab s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->YcR C s(Yh guestFn_get_pre_state_account_optional)(pre_fee zero_fee test_fee slab_fee).
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K Sl At M H;unfold pre_program,pre_fee in*;rewrite Rg in*.
refine(slab_lookup false false(Seq record_call Yhj)_ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&Q2&_&_&_);apply Ykc.
{ exact(YlJq C Rate root start bs pl rows n bo arr tx log builder msg fence first key T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_(YeG _ _ Q2)None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros u E Hu;destruct(record_step en u None Ke Me Se E)as(Su&Du&Au).
exact(witness_alive u(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu Su Du Au).
Qed.
Theorem account_slab(s:state 64 F):marks(Some true)s ->slab s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->YcR C s(Yh guestFn_get_account_optional)(YpP zero_fee test_fee slab_fee back_fee).
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K Sl At M H;unfold YlJt,YpP in*;rewrite Rg in*.
refine(slab_lookup true true YlJs _ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&_&_&_&Q5);apply Yxy;[exact Me| |].
- intros body ls rt Enter.
destruct(one_shot(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(pre_state_slab _(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A) (slab_frame en _ Se eq_refl)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ z(YeG _ _ Q5) (reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
  Definition slab_read {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e/\slab_forest e ws bs child nib kinds live.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition slab_reads {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_read e.
Definition slab_account_fee:N:=Eval vm_compute in YpP zero_fee test_fee slab_fee back_fee.
Lemma slab_account_fee_is:YpP zero_fee test_fee slab_fee back_fee=slab_account_fee.
Proof. vm_compute;reflexivity. Qed.
Print slab_fee. Print ready_fee. Print slab_account_fee.
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu QdpN.witness_rate root start(QfM.Ybu QdpQ.hot_layers) ->slab_reads root start ->Ybx lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&ws&child&nib&kinds&live&K&Sl).
rewrite<-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End Qdpe.
Module Qdpf.
Import Ql6.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN QG Qa3.
Import Qrc Qo7 QcU Qgw Qpe Qah Qh0 Qe4 Qbr Qac QT QsI Qcs Qjg.
Import ffi.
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
Import Qao.
Import SiteTracker.
Import Qgp QbF QdP Qcw Qkm QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qcs QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QZ QT Qag Qjd Qaa Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QJ Qab Qoj Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qkv Qrq Qe4.
Import panSem.
Import Qwq Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qxl Qsb Qcv8 Qd76 QcF Qar.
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
Import Qag Qah QQ QJ QN QG.
Import QdbM QdbN QaEU Qau Qar.
Import Qdpe Qag QZ.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition code_db(start s:S0):Prop:=exists ws bs tab keys nodes order cap rows,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yj s ws 16=panSem.Word tab/\w2n ws+40<=w2n bs/\ Ydj start tab/\88<=w2n tab/\YlHB order cap<=w2n ws/\w2n tab+88<=w2n ws/\ YKO s tab keys nodes order cap rows.
Definition code_words(tab ws:word 64)(b:word 64)(n:N):Prop:=b=tab/\n=w2n ws+40-w2n tab.
Lemma code_words_clear(s:S0)ws tab:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n tab<=w2n ws ->Yf2(code_words tab ws)s.
Proof.
intros Ws Le v item Live p len(-> & ->)b n Seg.
destruct Live as(hp&_&_&_&_& (Name&_&_&Room&Ready)).
rewrite Ws in Name;injection Name as<-.
pose proof(QayG.YQK s hp item Ready b n Seg)as Up.
unfold YU;left;lia.
Qed.
Example code_pins:keeps_key(strlit "ws")past_start driver=true/\List.forallb(entry_ok(strlit "ws")past_start)(functions guestAst)=true/\ keeps_key(strlit "bs")past_start driver=true/\List.forallb(entry_ok(strlit "bs")past_start)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma code_db_step(start s x:S0):code_db start s ->memaddrs x=memaddrs s ->be x=be s ->FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall ws tab,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yj s ws 16=panSem.Word tab ->forall b len a,code_words tab ws b len ->YA b len a ->memory x a=memory s a) ->code_db start x.
Proof.
intros(ws&bs&tab&keys&nodes&order&cap&rows&Ws&Bs&C16&Room&Low&Lo&Top&Le&Index)Dom En Gw Gb Keep.
assert(K:forall a,w2n tab<=w2n a ->w2n a+8<=w2n ws+40 ->memory x a=memory s a).
{ intros a A B;refine(Keep ws tab Ws C16 tab _ a(conj eq_refl eq_refl)_);unfold YA;lia. }
exists ws,bs,tab,keys,nodes,order,cap,rows.
split;[rewrite Gw;exact Ws|split;[rewrite Gb;exact Bs|split]].
- unfold Yj in*;rewrite K;[exact C16|rewrite Yo by(pose proof(w2n_lt bs);lia);lia|rewrite Yo by(pose proof(w2n_lt bs);lia);lia].
- split;[exact Room|split;[exact Low|split;[exact Lo|split;[exact Top|split;[exact Le|]]]]].
refine(YlHC s x tab keys nodes order cap rows ws Index Top Dom En _);intros a A B;apply K;[exact A|lia].
Qed.
Theorem code_db_heads input ctxt s0 k c(s:S0):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbO start c ->Yq4 start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YmV s ->Yq6 s c ->code_db start s ->forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->c<clock x ->code_db start x.
Proof.
intros D start U P Seeds Heads At Low Open Meter Db x Pre On Late.
destruct(YlHA input ctxt s0 k c s D U P Seeds Heads At Low Open Meter)as(bs&Bs&Keep).
pose proof(Qcs.Yck s x Pre)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
destruct code_pins as(W1&W2&B1&B2).
refine(code_db_step start s x Db(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))(Qbj.reached_byte_order _ _ _ _ Rx) (proj2(Yaj(strlit "ws")past_start W2 _ _ _ _(proj1 Ms)W1 Rx))(proj2(Yaj(strlit "bs")past_start B2 _ _ _ _(proj1 Ms)B1 Rx))_).
intros ws tab Ws C16.
destruct Db as(ws' &bs' &tab' &keys&nodes&order&cap&rows&Ws' &Bs' &C16' &Room&Lo&Lo88&Top&Le&_).
rewrite Ws in Ws';injection Ws' as<-;rewrite C16 in C16';injection C16' as<-;rewrite Bs in Bs';injection Bs' as<-.
refine(Keep(code_words tab ws)_(code_words_clear s ws tab Ws ltac:(lia))x Pre On Late).
intros b len(-> & ->);split;[exact Lo|split;[exact Lo88|split;lia]].
Qed.
End Qdpf.
Module Qdpg.
Import BBCopy QaJ.
Import Qab QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qat FrameIterationWork Qa5 QaR QaI QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QbV QN QG Qa3.
Import Qrc Qo7 QcU Qgw Qpe Qh0 Qbr QT QsI Qcs Qjg.
Import ffi.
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
Import Qao.
Import SiteTracker.
Import Qgp QbF QdP Qcw Qkm QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN QaJ.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qcs QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab Qoj Qaw QN QG.
Import BBPc BBJump BBSwap BBCopy Qet QbV Qkh.
Import QuL Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq Qb6 QcN QcO Qdq Qfe QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qxl Qcv8 Qd76 QcF.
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
Import Qaw QJ QN QG.
Import QdbM Qdpf.
  Definition first_heads_code:Prop:=covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start driver s ->2<=clock s ->~YmV s ->code_db start s).
Theorem loop_heads_code:first_heads_code ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~YmV head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->code_db start x).
Proof.
intro First;refine(Ybn _ _ _(Yae _ _ First(Yae _ _ Ygi(Yae _ _ YcE YeR)))).
intros input ctxt s0 k(Db&D&Facts&Meter&_);cbv zeta;intros head x At Open Pre On Tx.
assert(Time:2<=clock head).
{ pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Q;change(clock x<=clock head)in Q;lia. }
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(code_db_heads input ctxt s0 k(0+1)head D U1 P1 Seeds Heads At Time Open(Y5J input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open)(Db head At Time Open)x Pre On ltac:(lia)).
Qed.
End Qdpg.
Module Qdph.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl QcN QcO.
Import Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 Qdu QcL.
Import QI3 Qfg QOK.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QcN QcO Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import QAb QmN QWf.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
  Import QdU3 QdU4 QdU5.
Import IRBackCapBuilderShift.
Import QdU6.
Import string.
Import mlstring.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition ds_row:QiX.YbU:=(strlit "destroy_storage",([(0,18446744073709551615)],QdTr.quick_fee)).
Lemma ds_row_alive C root(start:state 64 HostMemory):12<=C ->QdTw.cheap_destroys root start ->QmN.Ybx C root start ds_row.
Proof.
intros Rate Ch ps body sh D s vs At M H _ _ _;cbn[fst snd ds_row]in*.
assert(Ds:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",panLang.One)],(QVM.YKw,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
intros r t k E Nt W A;exact(proj2(Ch s At)r t k E Nt W H A C Rate).
Qed.
Theorem destroy_in_rounds C:12<=C ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(QmN.Ybx C YR s)[ds_row]).
Proof.
intro Rate;apply(QWf.YPL 3).
refine(Ybn _ _ _ Yl5J).
intros input ctxt s0 k Ch Late s t At _;constructor;[|constructor].
exact(ds_row_alive C YR s Rate(Ch Late s At)).
Qed.
End Qdph.
Module Qdpi.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qh6 Qtm QDb Qmi QzZ QGd QMq QfD QAM Qpl QOJ QtM QSE Que QkH.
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
Import QN QQ QaN Qpl QcU QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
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
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QN QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi QdOm QdOn QJ Qap QaA Qc6 QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import Qap QQ Qc6 QcL QDX QdVx.
Import QdpH Qkr QiX Qfc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition Ylab:N:=Eval vm_compute in YlaR+100.
Section Get.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Lemma Ylac s z v:mapped s ->has_heap s ->evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z) ->room z+56<=room s.
Proof.
intros M H E.
assert(Shape:exists x a1 q,Yh guestFn_acct_empty=DecCall x One(strlit "acct_new")a1 q/\floor_ok q=true)by(eexists _,_,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(k0&a1&q&Shape&Fq);rewrite Shape in E.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_).
pose proof(Yl8x s _ _ body ls rt(Yh guestFn_acct_new)M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Shape2:exists x2 q2,Yh guestFn_acct_new=DecCall x2 One(strlit "alloc") [panLang.Const(n2w 56)]q2/\floor_ok q2=true)by(eexists _,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape2 as(k2&q2&Shape2&Fq2);pose proof B as B0;rewrite Shape2 in B.
destruct(bind_inv _ _ _ _ _ _ _ _ B Logic.I)as(b2&l2&r2&w2&x2&y2&En2&B2&Q2&T2&_).
destruct(alloc_arg _ b2 l2 r2 Me En2)as(-> &Arg).
assert(M2:mapped(set_locals l2(dec_clock(set_locals ls(dec_clock s)))))by exact M.
destruct(alloc_room _ _ _ M2 H Arg B2)as(Up&Hx2);change(room(set_locals l2(dec_clock(set_locals ls(dec_clock s)))))with(room s)in Up.
pose proof(YI _ _ _ _ B2 M2)as Mx2.
pose proof(proj1(YeC q2(set_var k2 w2(set_locals(locals(set_locals ls(dec_clock s)))x2))y2 _ Fq2 Mx2 Hx2 Q2 eq_refl))as Down.
change(room(set_var k2 w2(set_locals(locals(set_locals ls(dec_clock s)))x2)))with(room x2)in Down.
pose proof(YeC(Yh guestFn_acct_new)_ x _ ltac:(vm_compute;reflexivity)Me H B0 eq_refl)as(_&Hx).
pose proof(YI _ _ _ _ B0 Me)as Mx.
pose proof(proj1(YeC q(set_var k0 w(set_locals(locals s)x))y _ Fq Mx Hx R eq_refl))as Down2.
change(room(set_var k0 w(set_locals(locals s)x)))with(room x)in Down2.
rewrite(Yl8v y z T);rewrite(Yl8v y2 x T2)in Down2;lia.
Qed.
Definition Ylad:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_empty") [].
Definition Ylae:prog 64:=If(Cmp asm.Equal(Var Local(strlit "a")) (panLang.Const(n2w 1)))Ylad panLang.Skip.
Definition Ylaf:prog 64:=Seq Ylae(panLang.Return(Var Local(strlit "a"))).
Lemma Ylag s v:FLOOKUP(locals s)(strlit "a")=Some(ValWord v) ->eval s(Cmp asm.Equal(Var Local(strlit "a")) (panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(v=n2w 1)then n2w 1 else n2w 0)).
Proof. intro L;cbn[eval];rewrite L;reflexivity. Qed.
Lemma Ylah s:(forall v,FLOOKUP(locals s)(strlit "a")<>Some(ValWord v)) ->fst(evaluate(Ylae,s))=Some panSem.Error.
Proof.
intro N;rewrite evaluate_eqn;cbn[evaluate_body Ylae eval].
destruct(FLOOKUP(locals s)(strlit "a"))as[[[v]| |]|]eqn:L;try reflexivity;contradiction(N v eq_refl).
Qed.
Lemma Ylai s v:FLOOKUP(locals s)(strlit "a")=Some(ValWord v) ->v<>n2w 1 ->evaluate(Ylae,s)=(None,s) /\Qb5.Ybr s Ylae 20.
Proof.
intros L N;pose proof(Ylag s v L)as G;destruct(bool_decide(v=n2w 1))eqn:Z in G;[apply bool_decide_spec in Z;contradiction|].
split.
- unfold Ylae;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;unfold ValWord;cbn beta iota.
rewrite(proj2(bool_decide_spec(n2w 0=(n2w 0:word 64)))eq_refl);cbn[negb];rewrite evaluate_eqn;reflexivity.
- intros r t k E Nt W;unfold Ylae in W;rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;unfold ValWord in W;cbn beta iota in W.
rewrite(proj2(bool_decide_spec(n2w 0=(n2w 0:word 64)))eq_refl)in W;cbn[negb]in W.
rewrite ?YaW in W;cbn in W;injection W as<-;vm_compute;discriminate.
Qed.
Lemma Ylaj s u:mapped s ->has_heap s ->FLOOKUP(locals s)(strlit "a")=Some(ValWord(n2w 1)) ->evaluate(Ylae,s)=(None,u) ->room u+56<=room s.
Proof.
intros M H L E;pose proof(Ylag s _ L)as G;rewrite(proj2(bool_decide_spec(n2w 1=(n2w 1:word 64)))eq_refl)in G.
unfold Ylae in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;unfold ValWord in E;cbn beta iota in E.
assert(Z:bool_decide(n2w 1=(n2w 0:word 64))=false)by(vm_compute;reflexivity);rewrite Z in E;cbn[negb]in E.
destruct(Yl8t _ _ _ _ _ E)as(b&l&rt&v&z&En&B&T).
pose proof(Yl8x s _ _ b l rt(Yh guestFn_acct_empty)M En ltac:(vm_compute;reflexivity))as ->.
pose proof(Ylac(set_locals l(dec_clock s))z v M H B)as X;change(room(set_locals l(dec_clock s)))with(room s)in X.
rewrite(Yl8v z u T);exact X.
Qed.
  Theorem Ylak s z v k:mapped s ->has_heap s ->evaluate(Y9P,s)=(Some(panSem.Return v),z) ->source_work YF Y9P s=Some k ->k<=Ylab \/room z+56<=room s.
Proof.
intros M H E W.
assert(Shape:exists a1,Y9P=DecCall(strlit "a")One(strlit "get_account_optional")a1 Ylaf/\ (forall q,YF(DecCall(strlit "a")One(strlit "get_account_optional")a1 q:prog 64)<=20))by(eexists;split;[vm_compute;reflexivity|intro q;vm_compute;discriminate]).
destruct Shape as(a1&Shape&Sa);rewrite Shape in E,W.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_&Work).
destruct(Work k W)as(j&h&J&Hw& ->).
pose proof(Yl8x s _ _ body ls rt YlaP M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YeC YlaP _ x _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R1&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mx.
pose proof(opt_split _ Me H w x j B J)as Sp;change(room(set_locals ls(dec_clock s)))with(room s)in Sp.
set(en:=set_var(strlit "a")w(set_locals(locals s)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R1,Sp.
assert(La:FLOOKUP(locals en)(strlit "a")=Some w)by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
assert(Down:room y<=room en)by exact(proj1(YeC Ylaf en y _ ltac:(vm_compute;reflexivity)Mx Hx R eq_refl)).
rewrite(Yl8v y z T).
destruct w as[[w]|f|n f];try(exfalso;unfold Ylaf in R;destruct(Yl8u _ _ _ _ _ R)as[(u&E1&_)|(E1&_)];(refine((fun G:fst(evaluate(Ylae,en))=Some panSem.Error=>_)(Ylah en _));[rewrite E1 in G;discriminate G|intros v0 Bad;rewrite La in Bad;discriminate Bad])).
destruct(classical_dec(w=n2w 1))as[->|N].
- right;unfold Ylaf in R;destruct(Yl8u _ _ _ _ _ R)as[(u&E1&E2)|(E1&Ne)].
+pose proof(Ylaj en u Mx Hx La E1)as X;pose proof(YI _ _ _ _ E1 Mx)as Mu.
destruct(YeC Ylae en u _ ltac:(vm_compute;reflexivity)Mx Hx E1 eq_refl)as(_&Hu).
pose proof(proj1(YeC(panLang.Return(Var Local(strlit "a")))u y _ ltac:(vm_compute;reflexivity)Mu Hu E2 eq_refl));lia.
+exfalso;unfold Ylae in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;rewrite(Ylag en _ La),(proj2(bool_decide_spec(n2w 1=(n2w 1:word 64)))eq_refl)in E1;unfold ValWord in E1;cbn beta iota in E1.
assert(Z:bool_decide(n2w 1=(n2w 0:word 64))=false)by(vm_compute;reflexivity);rewrite Z in E1;cbn[negb]in E1.
unfold Ylad in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
repeat match type of E1 with context[match ?b with _=>_ end]=>destruct b end;discriminate E1.
- destruct(Ylai en w La N)as(Eg&Wg).
destruct Sp as[Sp|[Sp|Sp]];[left|right;lia|exfalso;injection Sp as ->;exact(N eq_refl)].
assert(Exact:Qb5.Ybr en Ylaf 41).
{ refine(Qpt.YrZ en Ylae _ 20 20 Wg _);intros u _ r0 t0 k0 _ _ H0.
rewrite YaW in H0;cbn[work_layer]in H0;injection H0 as<-;vm_compute;discriminate. }
pose proof(Exact _ _ _ R ltac:(discriminate)Hw)as X;pose proof(Sa Ylaf);unfold Ylab;unfold YlaR in Sp;lia.
Qed.
End Get.
End Qdpi.
Module Qdpj.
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
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG.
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
Import Qtm Qmi QzZ QMq QSE Que.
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
Import QN QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QN QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QdOm QdOn QJ QaA QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import QcL QDX QdVx.
Import QdpH Qkr QiX QmN Qfc.
Import Qdpi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition top_word:rng:=(0,18446744073709551615).
Definition set_row:mlstring*N:=(strlit "htab_set",QdVM.YL2).
Definition erase_given:=[set_row].
Definition erase_table:=Qdgn.op_rows erase_given.
Definition erase_loops:=Qdgn.op_loops.
Definition erase_rows:=Eval vm_compute in YgQ 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdph.ds_row].
Print erase_rows.
Definition Ylal:prog 64:=match Yl8y with Seq a _=>a|_=>panLang.Skip end.
Definition Ylam:prog 64:=match Yl8y with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition walk_fee p:N:=match awalk 12 erase_table erase_loops[]erase_rows 200[]p with Some n=>n|None=>0 end.
Definition call_fee:N:=Eval vm_compute in walk_fee Ylal.
Definition rest_fee:N:=Eval vm_compute in walk_fee Ylam.
Print call_fee.
Print rest_fee.
Definition miss_rows:=(strlit "decode_account_from_leaf",QdZe.leaf_cost)::(strlit "htab_set",QdVM.YL2)::QdiG.decoder_rows.
Definition miss_fee:N:=Eval vm_compute in match QdpK.wd_cost miss_rows Y9P with Some n=>n|None=>0 end.
Print miss_fee.
Definition Ylan:N:=Eval vm_compute in call_fee+Ylab+rest_fee+1000.
Definition Ylao:N:=Eval vm_compute in call_fee+miss_fee+rest_fee+1000.
Print Ylan.
Print Ylao.
Lemma call_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Ylal=Some call_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Ylam=Some rest_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_checked:YgQ 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdph.ds_row]=erase_rows.
Proof. vm_compute;reflexivity. Qed.
Lemma miss_checked:QdpK.wd_cost miss_rows Y9P=Some miss_fee.
Proof. vm_compute;reflexivity. Qed.
End Qdpj.
Module Qdpk.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qh6 Qtm QDb Qmi QzZ QGd QMq QfD QAM Qpl QOJ QtM QSE Que QkH.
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
Import QN QQ QaN Qpl QcU QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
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
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QN QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi QdOm QdOn QJ Qap QaA Qc6 QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import Qap QQ Qc6 QcL QDX QdVx.
Import QdpH Qkr QiX QmN Qfc Qki.
Import Qdpi Qdpj QkB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation Erase:=Yl8y.
Section Swept.
Context(s:state 64 HostMemory.HostMemory).
Hypothesis M:mapped s.
Hypothesis H:has_heap s.
Hypothesis Quick:QdTw.cheap_destroys Erase s.
Lemma given_rows:List.Forall(Ya9 Erase s)erase_given.
Proof.
constructor;[|constructor].
refine(Yeq Erase s "htab_set" _ _ _(YdP _ _ _ _(QdVM.YVW _)));vm_compute;reflexivity.
Qed.
Lemma rows_alive:List.Forall(Ybx 12 Erase s)erase_rows.
Proof.
rewrite<-rows_checked;apply YTU;[exact(Qdgn.op_rows_hold Erase s erase_given given_rows)|exact(Qdgn.op_loops_hold Erase s)|constructor|].
constructor;[|constructor];exact(Qdph.ds_row_alive 12 Erase s ltac:(discriminate)Quick).
Qed.
Lemma walked p n(u:state 64 HostMemory.HostMemory):awalk 12 erase_table erase_loops[]erase_rows 200[]p=Some n ->reached Erase s p u ->mapped u ->has_heap u ->YcR 12 u p n.
Proof.
intros Q R Mu Hu.
exact(YkZd 12 erase_table erase_loops[]erase_rows Erase s(Qdgn.op_rows_hold Erase s erase_given given_rows) (Qdgn.op_loops_hold Erase s) (List.Forall_nil _)rows_alive 200 p[]n u Q R Mu Hu(knows_none _ u)).
Qed.
Lemma miss_reached:Yb0 Erase s Y9P miss_fee.
Proof.
refine(QdpK.wd_cost_sound Erase s miss_rows Y9P miss_fee _ miss_checked).
constructor;[|constructor;[|apply QdiG.decoder_given]].
- refine(Yeq Erase s "decode_account_from_leaf" _ _ _(YdP _ _ _ _(@QdZe.account_price _)));vm_compute;reflexivity.
- refine(Yeq Erase s "htab_set" _ _ _(YdP _ _ _ _(QdVM.YVW _)));vm_compute;reflexivity.
Qed.
End Swept.
Lemma Ylap {F} (en y:state 64 F)v:mapped en ->has_heap en ->evaluate(Ylam,en)=(Some(panSem.Return v),y) ->room y+56<=room en.
Proof.
intros Mx Hx Q.
assert(Shape:exists a3 q,Ylam=Seq(panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")a3)q/\floor_ok q=true)by(eexists _,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(a3&q&Shape&F2);rewrite Shape in Q.
destruct(Yl8u _ _ _ _ _ Q)as[(c&C1&C2)|(C1&_)].
2:{ exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with context[match ?b with _=>_ end]=>destruct b end;discriminate C1. }
destruct(Yl8t _ _ _ _ _ C1)as(cb&cl&cr&cv&cz&Cn&Cb&Ct).
pose proof(Yl8x en _ _ cb cl cr Yl8z Mx Cn ltac:(vm_compute;reflexivity))as ->.
pose proof(Yl90(set_locals cl(dec_clock en))cz cv Mx Hx Cb)as Take;change(room(set_locals cl(dec_clock en)))with(room en)in Take.
pose proof(YI _ _ _ _ C1 Mx)as Mc.
pose proof(YeC Yl8z _ cz _ ltac:(vm_compute;reflexivity) (Mx:mapped(set_locals cl(dec_clock en)))Hx Cb eq_refl)as(_&Hz).
pose proof(Yl8w cz c Ct Hz)as Hc.
destruct(YeC q c y _ F2 Mc Hc C2 eq_refl)as(R3&_).
rewrite(Yl8v cz c Ct)in R3;lia.
Qed.
Lemma seq_split {F} a b(s t:state 64 F)r k:evaluate(Seq a b,s)=(r,t) ->source_work YF(Seq a b)s=Some k -> (exists u j1 j2,evaluate(a,s)=(None,u) /\source_work YF a s=Some j1/\evaluate(b,u)=(r,t) /\source_work YF b u=Some j2/\k=1+(j1+j2)) \/(evaluate(a,s)=(r,t) /\r<>None).
Proof.
intros E W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[o|]u]eqn:E1;rewrite<-?YaW in W.
- right;injection E as<- <-;split;[reflexivity|discriminate].
- left;destruct(YaD YF a s)as[j1 J1];rewrite J1 in W.
destruct(YaD YF b u)as[j2 J2];rewrite J2 in W.
exists u,j1,j2;split;[reflexivity|split;[exact J1|split;[exact E|split;[exact J2|injection W as<-;reflexivity]]]].
Qed.
Definition spare:N:=10^12.
Theorem erase_paid(s z:state 64 HostMemory.HostMemory)v k:mapped s ->has_heap s ->QdTw.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YF Erase s=Some k ->k+spare+3000000000000*room z<=3000000000000*room s.
Proof.
intros M H Quick E W.
assert(Shape:exists a2,Erase=Seq Ylal(DecCall(strlit "a")One(strlit "get_account")a2 Ylam) /\ (forall q,YF(DecCall(strlit "a")One(strlit "get_account")a2 q:prog 64)<=20) /\(exists a1,Ylal=panLang.Call(Some(None,None)) (strlit "destroy_storage")a1))by(eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|eexists;vm_compute;reflexivity]]).
destruct Shape as(a2&Shape&Sa& (a1&Call1)).
pose proof(reached_root Erase s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
set(tail:=DecCall _ _ _ a2 Ylam)in*.
destruct(seq_split _ _ _ _ _ _ E W)as[(u&j1&j2&E1&J1&E2&J2& ->)|(E1&_)].
2:{ exfalso;rewrite Call1 in E1;destruct(Yl8s _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
clear E W;rename E2 into E.
pose proof(walked s Quick Ylal call_fee s call_checked(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ s))M H _ _ _ E1 ltac:(discriminate)J1 eq_refl)as(P1&Hu).
pose proof(YI _ _ _ _ E1 M)as Mu.
assert(Rt:reached Erase s tail u)by exact(reached_child _ _ _ _ _ _ Root(seq_right_run _ _ s u E1)).
unfold tail in E,J2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work j2 J2)as(jg&jr&Jg&Jr& ->).
pose proof(Yl8x u _ _ body ls rt Y9P Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
assert(Rg:reached Erase s Y9P(set_locals ls(dec_clock u)))by exact(reached_child _ _ _ _ _ _ Rt(bound_run _ _ _ _ _ u _ ls rt En)).
pose proof(miss_reached s _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(Ylak _ x w jg Me Hu B Jg)as Sp;change(room(set_locals ls(dec_clock u)))with(room u)in Sp.
destruct(YeC Y9P _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(walked s Quick Ylam rest_fee en rest_checked(reached_child _ _ _ _ _ _ Rt Step)Mx Hx _ _ _ Q ltac:(discriminate)Jr eq_refl)as(P2&_).
pose proof(Ylap en y v Mx Hx Q)as Take.
pose proof(YeC Ylal s u _ ltac:(vm_compute;reflexivity)M H E1 eq_refl)as(R1&_).
pose proof(Sa Ylam)as Sb.
rewrite(Yl8v y z T).
assert(A1:call_fee+Ylab+rest_fee+30+spare+12*56<=3000000000000*56)by(vm_compute;discriminate).
assert(A2:call_fee+miss_fee+rest_fee+30+spare+12*112<=3000000000000*112)by(vm_compute;discriminate).
unfold tail in*;clear -P1 P2 Miss Sp Take R1 R2 Sb A1 A2.
set(st:=YF _)in*;clearbody st.
destruct Sp as[Sp|Sp];lia.
Qed.
End Qdpk.
Module Qdpl.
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
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG.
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
Import Qtm Qmi QzZ QMq QSE Que.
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
Import QN QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QN QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QdOm QdOn QJ QaA QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import QcL QDX QdVx.
Import QdpH Qkr QiX QmN Qfc.
Import Qdpi Qdpj Qln.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition erase_given:=[set_row].
Definition erase_table:=known(QdpK.wd_map erase_given)sharp_rows.
Definition erase_loops:=Qdgn.op_loops.
Definition erase_rows:=Eval vm_compute in YgQ 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdph.ds_row].
Print erase_rows.
Definition walk_fee p:N:=match awalk 12 erase_table erase_loops[]erase_rows 200[]p with Some n=>n|None=>0 end.
Definition call_fee:N:=Eval vm_compute in walk_fee Qdpj.Ylal.
Definition rest_fee:N:=Eval vm_compute in walk_fee Qdpj.Ylam.
Print call_fee.
Print rest_fee.
Definition miss_rows:=(strlit "record_pre_state_read",record_fee)::(strlit "decode_account_from_leaf",QdhX.leaf_cost)::set_row::QdiG.decoder_rows.
Definition miss_fee:N:=Eval vm_compute in match QdpK.wd_cost miss_rows Y9P with Some n=>n|None=>0 end.
Print miss_fee.
Lemma call_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Qdpj.Ylal=Some call_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Qdpj.Ylam=Some rest_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_checked:YgQ 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdph.ds_row]=erase_rows.
Proof. vm_compute;reflexivity. Qed.
Lemma miss_checked:QdpK.wd_cost miss_rows Y9P=Some miss_fee.
Proof. vm_compute;reflexivity. Qed.
Definition spare:N:=10^12.
Definition least_rate:N:=1500000000000.
Lemma Ylaq:call_fee+Ylab+rest_fee+30+spare+12*56<=least_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma Ylar:call_fee+miss_fee+rest_fee+30+spare+12*112<=least_rate*112.
Proof. vm_compute;discriminate. Qed.
End Qdpl.
Module Qdpm.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qh6 Qtm QDb Qmi QzZ QGd QMq QfD QAM Qpl QOJ QtM QSE Que QkH.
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
Import QN QQ QaN Qpl QcU QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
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
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QN QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi QdOm QdOn QJ Qap QaA Qc6 QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import Qbu Qap QQ Qc6 QcL QDX QdVx.
Import QdpH Qkr QiX QmN Qfc Qki.
Import Qdpi Qdpj Qdpk Qln Qny Qf5.
Import Qdpl QkB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation Erase:=Yl8y.
Lemma Ylas {F}:@Yb9 F YF(Yh guestFn_record_pre_state_read)record_fee.
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(ps,(Yh guestFn_record_pre_state_read,sh)))by(eexists _,_;vm_compute;reflexivity).
destruct D as(ps&sh&D);refine(YlaJ F _ _ _ _ _ D _);vm_compute;reflexivity.
Qed.
Section Swept.
Context(s:state 64 HostMemory.HostMemory).
Hypothesis M:mapped s.
Hypothesis H:has_heap s.
Hypothesis Quick:QdTw.cheap_destroys Erase s.
Lemma given_rows:List.Forall(Ya9 Erase s)erase_given.
Proof.
constructor;[|constructor].
refine(Yeq Erase s "htab_set" _ _ _(YdP _ _ _ _(QdVM.YVW _)));vm_compute;reflexivity.
Qed.
Lemma Ylat:forall f args out,erase_table f args=Some out ->Yw6 Erase s f args out.
Proof. exact(YkUc Erase s Yqd(QdpK.wd_map erase_given)sharp_rows YHT(QdpK.wd_env_ok Erase s erase_given given_rows) (YQS _)). Qed.
Lemma rows_alive:List.Forall(Ybx 12 Erase s)erase_rows.
Proof.
rewrite<-rows_checked;apply YTU;[exact Ylat|exact(Qdgn.op_loops_hold Erase s)|constructor|].
constructor;[|constructor];exact(Qdph.ds_row_alive 12 Erase s ltac:(discriminate)Quick).
Qed.
Lemma walked p n(u:state 64 HostMemory.HostMemory):awalk 12 erase_table erase_loops[]erase_rows 200[]p=Some n ->reached Erase s p u ->mapped u ->has_heap u ->YcR 12 u p n.
Proof.
intros Q R Mu Hu.
exact(YkZd 12 erase_table erase_loops[]erase_rows Erase s Ylat(Qdgn.op_loops_hold Erase s) (List.Forall_nil _)rows_alive 200 p[]n u Q R Mu Hu(knows_none _ u)).
Qed.
Lemma miss_reached:Yb0 Erase s Y9P miss_fee.
Proof.
refine(QdpK.wd_cost_sound Erase s miss_rows Y9P miss_fee _ miss_checked).
constructor;[|constructor;[|constructor;[|apply QdiG.decoder_given]]].
- refine(Yeq Erase s "record_pre_state_read" _ _ _(YdP _ _ _ _ Ylas));vm_compute;reflexivity.
- refine(Yeq Erase s "decode_account_from_leaf" _ _ _(YdP _ _ _ _(@QdhX.account_price _)));vm_compute;reflexivity.
- refine(Yeq Erase s "htab_set" _ _ _(YdP _ _ _ _(QdVM.YVW _)));vm_compute;reflexivity.
Qed.
End Swept.
Theorem Ylau(s z:state 64 HostMemory.HostMemory)v k:mapped s ->has_heap s ->QdTw.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YF Erase s=Some k ->k+spare+least_rate*room z<=least_rate*room s/\room z<=room s.
Proof.
intros M H Quick E W.
assert(Shape:exists a2,Erase=Seq Ylal(DecCall(strlit "a")One(strlit "get_account")a2 Ylam) /\ (forall q,YF(DecCall(strlit "a")One(strlit "get_account")a2 q:prog 64)<=20) /\(exists a1,Ylal=panLang.Call(Some(None,None)) (strlit "destroy_storage")a1))by(eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|eexists;vm_compute;reflexivity]]).
destruct Shape as(a2&Shape&Sa& (a1&Call1)).
pose proof(reached_root Erase s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
set(tail:=DecCall _ _ _ a2 Ylam)in*.
destruct(seq_split _ _ _ _ _ _ E W)as[(u&j1&j2&E1&J1&E2&J2& ->)|(E1&_)].
2:{ exfalso;rewrite Call1 in E1;destruct(Yl8s _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
clear E W;rename E2 into E.
pose proof(walked s Quick Ylal call_fee s call_checked(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ s))M H _ _ _ E1 ltac:(discriminate)J1 eq_refl)as(P1&Hu).
pose proof(YI _ _ _ _ E1 M)as Mu.
assert(Rt:reached Erase s tail u)by exact(reached_child _ _ _ _ _ _ Root(seq_right_run _ _ s u E1)).
unfold tail in E,J2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work j2 J2)as(jg&jr&Jg&Jr& ->).
pose proof(Yl8x u _ _ body ls rt Y9P Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
assert(Rg:reached Erase s Y9P(set_locals ls(dec_clock u)))by exact(reached_child _ _ _ _ _ _ Rt(bound_run _ _ _ _ _ u _ ls rt En)).
pose proof(miss_reached s _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(Ylak _ x w jg Me Hu B Jg)as Sp;change(room(set_locals ls(dec_clock u)))with(room u)in Sp.
destruct(YeC Y9P _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(walked s Quick Ylam rest_fee en rest_checked(reached_child _ _ _ _ _ _ Rt Step)Mx Hx _ _ _ Q ltac:(discriminate)Jr eq_refl)as(P2&_).
pose proof(Ylap en y v Mx Hx Q)as Take.
pose proof(YeC Ylal s u _ ltac:(vm_compute;reflexivity)M H E1 eq_refl)as(R1&_).
pose proof(Sa Ylam)as Sb.
rewrite(Yl8v y z T).
pose proof Ylaq as A1;pose proof Ylar as A2.
unfold tail in*;clear -P1 P2 Miss Sp Take R1 R2 Sb A1 A2.
set(st:=YF _)in*;clearbody st.
unfold least_rate in*;destruct Sp as[Sp|Sp];split;lia.
Qed.
Theorem erase_paid C(s z:state 64 HostMemory.HostMemory)v k:least_rate<=C ->mapped s ->has_heap s ->QdTw.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YF Erase s=Some k ->k+spare+C*room z<=C*room s.
Proof. intros Le M H Quick E W;destruct(Ylau s z v k M H Quick E W)as(X&Y);clear -Le X Y;nia. Qed.
End Qdpm.
Module Qdpn.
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
Import QN QT Qbb QfC QaP QJ Qeg Qab QaN.
Import words alignment.
Import Qau Qa7.
Import QaP ProtectedGlobal.
Import Qbu Qap QaA QT QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import alignment.
Import QJ QN QT Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import Qap QaA QbY QaP Qat QtL.
Import SiteTracker Qanb.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qbu Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qau Qbs QN QT QJ QaX QaT Qab QbJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import QN1 Qb0z QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qap Qbs QhK QcYT QcYU QT QaI QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QsD QpI Qsc Qpz QcfU QcfT QcfS QcfK QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Qat Qpe Q0K QlO QhE Qjw QcU QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 Qmi QiH Qjg QcZK.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qbu.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI QT Qao QN Qap QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW QbsK.
Import QD2 Q8Z QRs Q4Y QbRT QgG Qbr QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN Qbgf QbO Qt4 QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN Qfx QaI QJ Qa5 Qap QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qbu Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer Qap QaA QaX QT Qom QaMh Qzs QCy Qcw QAm QbLX QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QAZ QN.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab QgA QfJ QmF QgG Qa3 Qbr Qap QaA QaR Qkn Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qmo QSD.
Import FrameIterationWork Qa5 QaR QiH Qpg Qsg.
Import Qrc Qpz QhE QaA QbF Qa3 Qap QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw.
Import BBCopy.
Import QpI Qpe Qh0 Qbr QsI Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF.
Import QcHx QiG.
Import Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ Qdr Qab QaP QT QJ QN QEx Qau Qiq Qat QaT QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 QaI.
Import QSE QbX QXm QPS QcqA Qtm.
Import QQ1 QcqF QJ QN QT QbX QiG.
Import Qcq8 QaX.
Import QaYo.
Import Qc3S.
Import QaZU QaY7.
Import Qc3I QQ1.
Import Qa7.
Import QcK QaP QEx Qc4 Qke Qdr QqC QJ Qab QN QT QaT Qau QdDw Qp8 QcqA QPS Qcq9 QcU QdE2 QdDh QdDi.
Import QiG QfA ProtectedGlobal.
Import SiteTracker QXm.
Import QzZ Qtm QdDc QaN QdDv QdE0 QdE4 QdES QdEo QdFk.
Import Qau.
Import QaR Qe3 QT QN Qbu QdW Qgr Qap QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb.
Import SiteTracker QdDc.
Import QcJL QcJV QdIT QdKF QsF QdKJ QdKL QT QN.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QDX QaA QbY QaR Qap.
Import Qbu IRPreSettled.
Import Qo8 QaT.
Import QZA Qa7 Qau QcL QdVP QdVQ QdVW.
Import extra.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qbu Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qbu Qap QaA QT.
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
Import QN QT.
Import Qap QaA Qbu FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qxb Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz QbY QDX.
Import IRPreSettled QdKk Qdnw Qfc Qf5 QdJL.
Import QfA.
Import IRPreSettled QdVP.
Import QdVX Qdp4 QaT Qau.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation Yia:=(Yh guestFn_idx_start_account).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition least_rate:N:=1600000000000.
Definition Ylav:state2:=((((fst accounted|+ (strlit "decode_account_from_leaf",QdhX.leaf_cost)) |+ (strlit "ws_account_leaf",QdZU.leaf_steps)) |+ (strlit "record_pre_state_read",QdpH.record_fee)) |+ (strlit "htab_set",QdVM.YL2),snd accounted).
Lemma Ylaw:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "decode_account_from_leaf"))=Some QdhX.leaf_body.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylax:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "record_pre_state_read"))=Some(Yh guestFn_record_pre_state_read).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylay:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set).
Proof. vm_compute;reflexivity. Qed.
Local Opaque accounted QdhX.leaf_cost QdZU.leaf_steps QdhX.leaf_body QdpH.record_fee QdVM.YL2.
Lemma Ylaz {F}(a:state2)f1 f2 f3 f4 p1 p2 p3 p4 n1 n2 n3 n4:good F a ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f1)=Some p1 ->@Yb9 F YF p1 n1 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f2)=Some p2 ->@Yb9 F YF p2 n2 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f3)=Some p3 ->@Yb9 F YF p3 n3 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f4)=Some p4 ->@Yb9 F YF p4 n4 ->good F((((fst a|+ (f1,n1)) |+ (f2,n2)) |+ (f3,n3)) |+ (f4,n4),snd a).
Proof.
intros(Env&All)D1 B1 D2 B2 D3 B3 D4 B4.
exact(conj(YlZa _ _ _ _(YlZa _ _ _ _(YlZa _ _ _ _(YlZa _ _ _ _ Env D1 B1)D2 B2)D3 B3)D4 B4)All).
Qed.
Lemma Ylb0 F:good F Ylav.
Proof.
exact(Ylaz accounted(strlit "decode_account_from_leaf")(strlit "ws_account_leaf")(strlit "record_pre_state_read")(strlit "htab_set")QdhX.leaf_body(Yh guestFn_ws_account_leaf)(Yh guestFn_record_pre_state_read)(Yh guestFn_htab_set)QdhX.leaf_cost QdZU.leaf_steps QdpH.record_fee QdVM.YL2(accounted_good F)Ylaw(@QdhX.account_price F)YlZZ(QdZU.YlEM F)Ylax(@Qdpm.Ylas F)Ylay(QdVM.YVW F)).
Qed.
Definition Ylb1:state2:=List.fold_left(YkgZ trial_text)YlZd Ylav.
Lemma Ylb2 F:good F Ylb1.
Proof. unfold Ylb1;apply(Ykgb F _(trial_text_ok F)),Ylb0. Qed.
Definition lean_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text Ylb1 60 p[])else None.
Definition start_quote:=Eval vm_compute in lean_quote Yia.
Definition Ylb3:N:=Eval vm_compute in match start_quote with Some n=>n|None=>0 end.
Print Ylb3.
Lemma Ylb4:lean_quote Yia=Some Ylb3.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylb5:Ylb3<=least_rate*80.
Proof. vm_compute;discriminate. Qed.
Local Opaque Ylb1.
Lemma Ylb6 {F} root(start:state 64 F)p n:lean_quote p=Some n ->YbF 0 root start p n.
Proof.
unfold lean_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(Ylb2 F)as(Nm&All).
exact(proj1(cost_sound(known(fst Ylb1)(snd Ylb1))_ 60 p s[]o(known_ok F(fst Ylb1)(snd Ylb1)Nm All)(YkgY F trial_text 60(fst Ylb1)(snd Ylb1)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
End Qdpn.
Module Qdpo.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qc6 Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA QZ Qa6 QuP QbY Qab.
Import QU QMm QtJ.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QQ QdP QG5 QIO QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ.
Import Parameters.
Import HostMemory.
Import Qat QT QU QQ QJ Qab QnN QN QaT QaL Qau Qkr QmN QZ QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QaC Qar QnM Q4q QQz.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR Qpc QbY.
Import Qc6 Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA QZ Qa6 QuP QbY Qab.
Import QU QMm QtJ.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QZ QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV QZ Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG QT Qj5 QU Qer Qa5 QaP QQ QdP QG5 QIO QAZ QBo QgA Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QTw QnM.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5 Qkr QmN QAb QJ Qfc Qf5.
Import QaL QaC Qha QWO Qnr.
  Definition lean_rate:N:=1600000000000.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition call_plan:list(mlstring*list rng):=[(strlit "sk_make",[top;top]);(strlit "ws_get_code",[top])].
Definition call_table:list YbU:=fold_live lean_rate(op_rows decoder_rows)op_loops[]200 call_plan[set_only_row].
Definition part_walk p:option N:=lwalk lean_rate(op_rows decoder_rows)op_loops[]call_table 200[]p.
Definition eq_walk:option N:=option_map fst(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YF getc+(eq_fee+((1+(if1_fee+ (YF(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUn.get_60+ (1+(if2_fee+(1+((YF block_get+(QdUn.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbU:=(strlit "get_code",([top;top],code_fee)).
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yam e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.Yhd s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yj u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(Qhq.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QCA.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yj;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->YcR lean_rate(set_locals ls(dec_clock u))b QdUn.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.Yhd u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,QbS.Yai;right;split;reflexivity).
assert(In0:YA fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qays.YeUg en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUn.YW0 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Lemma low_set_row {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->Ybx lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(QTw.Ykbq lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma call_table_hold {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->List.Forall(Ybx lean_rate root start)call_table.
Proof.
intro Sets;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start decoder_rows(decoder_given root start))|apply op_loops_hold|constructor|].
constructor;[exact(low_set_row root start Sets)|constructor].
Qed.
Local Opaque call_table.
Theorem code_call_alive {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybx lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->YcR lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YjG _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-YcR _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(YeA _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(YEE lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YGJ root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply Ykc;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Yxy;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply Ykc;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUn.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply Ykc.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply Ykc;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Import IRPreSettled.
Local Opaque op_rows.
  Lemma memeq_three {F}(root:prog 64)(start:state 64 F)a b w:w2n w=32 ->returned root start 0 lean_rate(strlit "memeq")[Var Local a;Var Local b;panLang.Const w]eq_fee.
Proof.
intros Wd s body ls rt z v j R M H En B J.
assert(w=n2w 32)as ->by(rewrite<-Wd,n2w_w2n;reflexivity).
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
assert(Tq:exists ret,op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]=Some(eq_fee,ret)).
{ pose proof parts_checked as K;apply andb_true_iff in K as(K&_);apply same_as_eq in K;unfold eq_walk in K.
destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|];[|discriminate K];cbn in K;injection K as ->;exists ret;reflexivity. }
destruct Tq as(ret&Tq).
assert(Le:j<=eq_fee).
{ refine(proj1(YGJ root start(op_rows decoder_rows)(op_rows_hold root start decoder_rows(decoder_given root start))(strlit "memeq")_ eq_fee ret _ vs body ls rt s[]_ z j _ R M(knows_none _ s)eq_refl V L B _ J));[|discriminate].
exact Tq. }
assert(body=Yh guestFn_memeq)as ->.
{ assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "memeq"))=Some(Yh guestFn_memeq))by(vm_compute;reflexivity).
unfold lookup_code in L;destruct(FLOOKUP Yi(strlit "memeq"))as[[ps[b0 r0]]|];[|discriminate L];cbn in D;injection D as ->.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _;reflexivity. }
destruct(YeC(Yh guestFn_memeq)(set_locals ls(dec_clock s))z _ ltac:(vm_compute;reflexivity)M H B eq_refl)as(Rz&Hz).
split;[change(room(set_locals ls(dec_clock s)))with(room s)in Rz;nia|exact Hz].
Qed.
End Qdpo.
Module Qdpp.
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
Import QN QT QU Qbb QfC QaP QQ QJ Q8E Qew Qeg Qab Qar QaN.
Import words alignment.
Import Qau Qar Qa7 Qag.
Import Q8E QaP ProtectedGlobal.
Import QQ QaA QT QU QN QdP QaR Qab Qe3 QbY QqB Qao Qbb Qgv Qa6 Qa2x.
Import alignment.
Import QG Qag QQ QJ QN QT QU Qbs QaI QaX QaT QgU QbX Qab Qau Qfq Qa7 Qar QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import list.
Import alist.
Import QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qes.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat QQm Qar Qau Qbs QN QT QJ Qag QU QG QQ QaX QaT Qab QbJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import QN1 QZY Qb0z QQ QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QU QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QbW QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qew Qqx Qm9 Q8L Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qar Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qes.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qag Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx QvN.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qar Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c Qbiu QbW QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qes Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qk1 Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc Qar.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb Qag QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG QkH.
Import Qag Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qnv Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF Q8A.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo Qsf QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT Qag QU QQ QJ QN QEx Qau Qar Qiq Qat QG QaT QDo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 Qew QaI.
Import Qrv Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QG QJ QN QT QU QQ QbX QiG.
Import Q0r Qcq8 QaX.
Import QaYo.
Import Qc3S.
Import QaZU QaY7.
Import Qc3I QQ1.
Import Qa7.
Import QcK QaP QU QEx Qc4 Qke Qdr QbW QqC QJ Qab QQ QG QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA Qar ProtectedGlobal.
Import SiteTracker Q9R Qrv QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdDy Qag QdES QdEo QdFk.
Import QdFo QdBm Qau.
Import QaR Qe3 QU QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau QcIx QcJ1 QdEo QcJb QRM.
Import SiteTracker QdDc QdFo.
Import QcJL QcJV QdIT QdKF QsF QdKJ QdKL QU QT QN.
Import QuM Qp5 Qjf Qe7 Qes QJ Qe3 QhC Qag QDX QaA QbY QaR.
Import IRPreSettled.
Import Qo8 Qar QaT.
Import QZA QTP Qa7 Qau QbW QQ Q26 Q8E Qb5z Qc6 QcL QEu QdVP QdVQ QdVW.
Import extra.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Import SourceSemantics.
Import QRM QaA.
Import string.
Import mlstring.
Import Ast.
Import QRM QaA QT.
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
Import QN QT.
Import QQ QaA FrameIterationWork QJ QbY.
Import QaN QU QdW Qfc Qii Qf5 QnI QdJL Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qc6 QcL Qwz QbY QDX.
Import QEu IRPreSettled QdKk Qfc Qf5 QdJL.
Import QdaD QfA.
Import QEu IRPreSettled QdVP QdoH Qdov.
Import QdVX Qdp4 QdpG Qdpn QaT QbW Qau Q8E Qar.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Local Abbreviation Yia:=(Yh guestFn_idx_start_account).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Local Opaque Ylb1 lean_quote.
  Section Gap.
Context {F:Type}.
Definition gapped(p:prog 64)(d:N):=forall(s t:state 64 F)r,mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s.
Definition idle(p:prog 64):=forall(s t:state 64 F)r,mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s/\has_heap t.
Lemma Ylb7 calls p:floor_ok p=true ->List.forallb(entry_ok(strlit "heap_ptr")(Qm6.in_list calls))(functions guestAst)=true ->keeps_key(strlit "heap_ptr")(Qm6.in_list calls)p=true ->idle p.
Proof.
intros Fl K1 K2 s t r M H E S.
destruct(YeC p s t r Fl M H E(YTe r S))as(_&Ht);split;[|exact Ht].
pose proof(Yap _ _ K1(p,s)(proj1 M)K2 _ _ E)as Same;cbn[snd]in Same.
unfold room,Yru;rewrite Same;reflexivity.
Qed.
Lemma Ylb8 p d:@takes F p d ->gapped p d.
Proof. intros T s t r M H E S;right;exact(proj1(T s t r M H E S)). Qed.
Lemma gap_dec key sh e q d:gapped q d ->gapped(Dec key sh e q)d.
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.
Lemma gap_seq p q d:idle p ->gapped q d ->gapped(Seq p q)d.
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;left;exact(proj1(P s u _ M H L S)).
- destruct(P s u None M H L eq_refl)as(X&Y);rewrite<-X;exact(Q u t r(YI _ _ _ _ L M)Y E S).
Qed.
Lemma gap_bind key sh f args q d: (forall(s:state 64 F)body ls rt,mapped s ->QJ.entry_call s f args body ls rt ->idle body) ->gapped q d ->gapped(DecCall key sh f args q)d.
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
destruct(P s body ls rt M ltac:(exists vs;auto)(set_locals ls(dec_clock s))z _ M H B eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;pose proof(Q en y o(YI _ _ _ _ B M)Y Qe S)as X2;change(room en)with(room z)in X2 end.
lazymatch goal with|-room ?w=_ \/_=>change(room w)with(room y)end;rewrite<-X;exact X2.
Qed.
End Gap.
Definition part_a:prog 64:=match Yia with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition part_b:prog 64:=match Yia with Dec _ _ _(Seq _(Seq b _))=>b|_=>panLang.Skip end.
Definition part_h:prog 64:=match Yia with Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq h _))))=>h|_=>panLang.Skip end.
Definition Ylb9:list(exp 64):=[Var Global(Yaf false);Var Local(strlit "kb")].
Lemma YlbA:Yia=Dec(strlit "kb")One(Var Global Ybt)(Seq part_a(Seq part_b(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")Ylb9(Seq part_h YlZi)))).
Proof. vm_compute;reflexivity. Qed.
Definition YlbB:list mlstring:=Eval vm_compute in strlit "htab_get"::(Qra.Yob(Seq part_a part_b)++Qra.Yob getb).
Lemma YlbC:List.forallb(entry_ok(strlit "heap_ptr")(Qm6.in_list YlbB))(functions guestAst)=true/\ (forallb(fun p=>keeps_key(strlit "heap_ptr")(Qm6.in_list YlbB)p&&floor_ok p)[part_a;part_b;part_h;getb]=true/\taken 60 YlZi=Some 80).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlbD {F} p:List.In p[part_a;part_b;part_h;getb] ->@idle F p.
Proof.
intro I;destruct YlbC as(K&L&_);rewrite forallb_forall in L;specialize(L p I);apply andb_true_iff in L as(L&Fl).
exact(Ylb7 YlbB p Fl K L).
Qed.
Lemma YlbE {F}:@gapped F Yia 80.
Proof.
rewrite YlbA;apply gap_dec,gap_seq;[apply YlbD;cbn;auto|apply gap_seq;[apply YlbD;cbn;auto|]].
apply gap_bind;[|apply gap_seq;[apply YlbD;cbn;auto|exact(Ylb8 _ _(Yl55 60 YlZi 80(proj2(proj2 YlbC))))]].
intros s b ls rt M En;pose proof(YxX s "htab_get" _ b ls rt _ M En ltac:(vm_compute;reflexivity))as ->;apply YlbD;cbn;auto.
Qed.
  Definition get28:N:=Eval vm_compute in match YXT 28 with Some c=>100+Yl79 28+c|None=>0 end.
Lemma quick28 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 28 ->calm s(Yh guestFn_htab_get)get28.
Proof. intros T R;destruct(YXT 28)as[c|]eqn:C;[|vm_compute in C;discriminate C];pose proof(Yl7F s tab 28 c T R eq_refl C)as X;vm_compute in C;injection C as<-;exact X. Qed.
Section Index.
Context {F:Type}.
Definition YlbF(hp:word 64)r(buf:word 64)(s:state 64 F):=mapped s/\FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq r)) /\YaC s hp r/\Ya s(strlit "kb")buf.
Lemma YlbG p s t hp r buf:YBw p ->w2n buf+64<=dimword 64 ->Yav r=28 -> (forall b n,YV r b n ->YU b n buf 64) ->YlbF hp r buf s ->evaluate(p,s)=(None,t) ->YlbF hp r buf t.
Proof.
intros Piece Fit Sz Apart(M&Name&Ready&K)Run.
destruct(YMe s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YI _ _ _ _ Run M)|split;[|split;[|unfold Ya;rewrite Loc;exact K]]].
- rewrite<-Name;refine(ProtectedGlobal.globals_check_sound _ _(YvL _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];vm_compute;reflexivity.
- pose proof Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg(Lo&Hi).
specialize(Apart b n Seg);unfold YU in Apart;apply Around;lia.
Qed.
Implicit Type s:state 64 F.
Definition YlbH:N:=200000.
Theorem YlbI s:mapped s ->index_site s ->calm s Yia YlbH.
Proof.
intros M(hp&r&buf&_&KB&Fit&Name&Sz&Ready&Apart).
rewrite YlbA;assert(Pa:YBw part_a)by(left;vm_compute;reflexivity);assert(Pb:YBw part_b)by(right;left;vm_compute;reflexivity).
unfold YlbH.
by_dec 199000;[fee|].
intros v V _;cbn[eval]in V;rewrite KB in V;injection V as<-.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(P:YlbF hp r buf s1)by(split;[exact M|split;[exact Name|split;[exact(Yetz s s1 eq_refl eq_refl eq_refl hp r Ready)|unfold Ya,s1;apply YsC]]]).
clearbody s1.
by_seq 40000 150000;[lia|exact(Yl7U s1 _(proj1 P)Pa)|intros u E _ _].
pose proof(YlbG _ s1 u hp r buf Pa Fit Sz Apart P E)as Pu.
by_seq 40000 100000;[lia|exact(Yl7U u _(proj1 Pu)Pb)|intros u1 E1 _ _].
pose proof(YlbG _ u u1 hp r buf Pb Fit Sz Apart Pu E1)as(Mu&Nm&Rd&Kb).
by_bind get28 200;[unfold get28;fee| |].
- refine(get_calm u1 _(Yq r)(ValWord buf)28 get28 Mu _(Yl7R u1 hp r 28 Mu Rd Sz)(fun x=>quick28 x _)).
unfold Ylb9;cbn[extra.OPT_MMAP eval];rewrite Nm,Kb;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[fee|by_quote|intros;exact(Yl6x _ _ _ _(Yl55 60 YlZi 80(proj2(proj2 YlbC)))eq_refl)].
Qed.
End Index.
Theorem YlbJ {F}(root:prog 64)(start:state 64 F)C:least_rate<=C ->(forall s,reached root start Yia s ->index_site s) ->settled root start 0 C Yia YlbH.
Proof.
intros Le Sites.
assert(Fl:floor_ok Yia=true)by(vm_compute;reflexivity).
refine(YlZ4 root start 0 C Yia Ylb3 YlbH 80 _(N.le_0_l _)_ _ _).
- pose proof(Yl6h root start 0 0 Yia Ylb3 0(Ylb6 root start Yia Ylb3 Ylb4)(Yl4y Yia Fl))as Z.
rewrite N.sub_0_r in Z;exact Z.
- rewrite N.sub_0_r;exact(N.le_trans _ _ _ Ylb5(N.mul_le_mono_r _ _ 80 Le)).
- intros s t r _;exact(YlbE s t r).
- intros s R M;exact(YlbI s M(Sites s R)M).
Qed.
End Qdpp.
Module Qdpq.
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
Import QN QT Qa6 QlW QQ Qae Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QQ Qag.
Import list.
Import QN QT Qbb QfC Qab QaP QQ Qae QJ Qeg.
Import panSem.
Import QfA Qav QbJ QJ QaX QQ QaA QT QN QdP QaR Qae Qab Qe3 QbY QqB Qao Qbb Qgv Qa6.
Import words alignment.
Import Qag QQ QJ QN QT Qbs QaI QaX Qae QaT QgU QbX Qab Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QaA QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import alist.
Import Qch QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qes Qbq.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qjc Qh8.
Import QN1 QKQ Qat QQm Qav Qau Qbs QN QT QJ Qag QQ QaX Qae QaT Qab QbJ.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbJ QaX.
Import QN1 QZY Qb0z QQ QaI Qfx QJ Qab Qfp QN Qae Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau QaA Qbs QhK QcYT QcYU QT QQ QaI QJ Qab QN Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Q8L Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qch QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import Q5S.
Import Qkh Qg1 Qpc.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qmo QuM Qjf QbX Qe7 QpM QSX Qvv QyQ QaR QfC Qa3.
Import Qes Qbq.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qke QBE Qsu Qag Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qav QIH QJd QaI QT Qao QN QQ QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx QvN.
Import Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX Qgq.
Import QGW.
Import Q4O Qbq.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QR0 QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 Q8Z QRs Q4Y QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qch Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaI QJ Qa5 QaA QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import QR0 QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN QgU QbX Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC Qbq QLr Qes Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qjc Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV Qav.
Import Qeg.
Import Q73 Qae QbRb Qag.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaA QaX QT Qom QaMh Qzs QQ Qch QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QkH.
Import Qag Qch Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QT.
Import Qat QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab QgA QfJ QmF Qae QgG Qa3 QpW Qbr QaA QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qnv Qg1 Qsd Qht QoW Qmo QSD.
Import Qun.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QaA QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF Q8A.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo Qsf QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qjc Qh8.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qdr Qab QaP QT Qag QQ QJ QN QEx Qau Qiq Qat Qae QaT Qav QDo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QJ QN QT QQ QbX Qae Qav QiG.
Import Q0r Qcq8 QaX.
Import QaYo.
Import Qc3S.
Import QaZU QaY7.
Import Qc3I QQ1.
Import Qa7.
Import QcK QaP QEx QbQ5 Qav Qc4 Qke Qpc Qao1 Qdr QqC QJ Qab QQ QN QT QaT QcvF QcvH QctR QGd Q63 Q2M Qau Qae QdDw Qc3X Qp8 QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG QfA ProtectedGlobal.
Import SiteTracker Q9R Qrv QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QdE3 QaN QdDv QdDz QdE0 QdE4 QdE5 QdDy Qag QdES QdEo QdFk.
Import QdFo QdBm Qpc Qau.
Import QaR Qe3 QT QN QQ QdW Qgr QAQ QaA QJ QbY QaT Qau Qjc QcIx QcJ1 QdEo QcJb Qae.
Import QdDc QdFo QcJL QcJV QdIT QdKF QsF QdKJ QdKL.
Import QA2 QuM Qp5 Qjf Qe7 Qes Qe3 Qbq QhC Qav.
Import QDX QbY QaR.
Import IRPreSettled.
Import Qo8 Qbb QfC.
Import QN Qf1 QZh.
Import QaA QhS Qa6 Qao Qgv QdP QqB Q6y Q8m QXi Qha QaBZ Qms Qhi Qgq Qj0 Qh8.
Import Qch SiteTracker QiQ.
Import QJ Qeg Qab QaN Qjc Qag QT.
Import QaP ProtectedGlobal.
Import QaT.
Import QZA QTP Qa7 Qau Qae QQ Qb5z QdVU Qc6 QcL QEu QdVP QdVQ QdVV QdVX.
Import extra.
Import Qdr QBq Qdon Qdoo Qdop Qdoq Qkr Qxu Qdor.
Import Qjc Qav SiteTracker Qdos.
Import Qag QdoE QEu IRPreSettled QdoH.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qdp2 Qdov QdpG Qdpn Qdpp.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YcB.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition one_rate:N:=800000000000.
Definition list_open:=List.map strlit["bal_ensure_account";"lst_push";"htab_set";"htab_get"].
Definition no_fee(f:mlstring):option N:=None.
Definition no_call(f:mlstring)(args:list(exp 64)):option N:=None.
Definition list_quote(p:prog 64):option N:=Qdou.site_quote one_rate Qdny.scan_quote list_open no_fee no_call 60 p.
Lemma no_fee_ok {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->no_fee f=Some n ->YbF 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Lemma no_call_ok {F}(root:prog 64)(start:state 64 F):forall f args n,no_call f args=Some n ->returned root start 0 one_rate f args n.
Proof. intros f args n Q;discriminate Q. Qed.
Section Quoted.
Local Opaque Qdou.site_quote Qdny.scan_quote list_open no_fee no_call.
Lemma list_quote_ok {F}(root:prog 64)(start:state 64 F)p n:list_quote p=Some n ->settled root start 0 one_rate p n.
Proof. unfold list_quote;exact(Qdou.YlZ3 root start 0 one_rate Qdny.scan_quote list_open(Qdny.scan_quote_ok root start)no_fee(no_fee_ok root start)no_call(no_call_ok root start)60 p n). Qed.
End Quoted.
Theorem YlbK {F}(e:state 64 F):mapped e ->has_heap e ->code_ready e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->YcR Qdpo.lean_rate e(Yh guestFn_get_code)Qdpo.code_fee.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R&O&Sk)(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
refine(Qdpo.code_call_alive(Yh guestFn_get_code)e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(QWO.YlKq e u bs pl rows n bo arr tx log b msg fe fi M R O Sk Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(QWO.Yp7(Yh guestFn_get_code)e e2(proj2 QWO.own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
Lemma YlbL {F}(s t:state 64 F):index_site s ->globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->index_site t.
Proof.
intros(hp&r&buf&H&K&Fit&Nm&Sz&Rd&Ap)G Me D B;exists hp,r,buf;unfold Yn in*;rewrite G.
split;[exact H|split;[exact K|split;[exact Fit|split;[exact Nm|split;[exact Sz|split;[|exact Ap]]]]]].
exact(Qb5z.Yetz s t Me D B hp r Rd).
Qed.
Local Abbreviation startb:=(Yh guestFn_idx_start_account).
Local Abbreviation mark_of p:=(fun q:prog 64=>QW5.Ylo q p).
Definition start_users:=Eval vm_compute in users(strlit "idx_start_account").
Example start_closed:forallb(YaG(mark_of startb)(YlZJ start_users))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_scope:excludes_site(mark_of startb)(fun g=>bool_decide(g=strlit "idx_start_account")||YlZJ start_users g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example start_own:QWO.YJU startb=true/\QW5.Ylo startb startb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YlYQ y.
Hypothesis Sites:forall q y,lreach asb x q y ->index_site y.
Local Abbreviation rate:=least_rate.
Definition short_ok(p:prog 64):bool:=match list_quote p with Some n=>n<=?(least_rate-one_rate)*8|None=>false end&&(floor_ok p&&arena_check YlXY p).
Example short_checked:short_ok balance&&(short_ok nonce&&short_ok code_change)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlbM:one_rate<=least_rate.
Proof. vm_compute;discriminate. Qed.
Lemma short_parts p:short_ok p=true ->(exists n,list_quote p=Some n/\n<=(least_rate-one_rate)*8) /\floor_ok p=true/\arena_check YlXY p=true.
Proof.
unfold short_ok;intro Ok;apply andb_true_iff in Ok as(Sh&Ok);apply andb_true_iff in Ok as(Fl&Ck);split;[|exact(conj Fl Ck)].
revert Sh;generalize(list_quote p);intros[n|]Sh;[exists n;split;[reflexivity|exact(proj1(N.leb_le _ _)Sh)]|discriminate Sh].
Qed.
Local Opaque list_quote least_rate one_rate short_ok arena_check YlXY.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->Yzy(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(YlZT p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlZ4 asb x one_rate least_rate p n b 8(list_quote_ok asb x p n Qq)YlbM Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlYj _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlYh.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlYj _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YlZK(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlYm _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YeC drop s t r ltac:(vm_compute;reflexivity)M H E(YTe r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yap _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,Yru;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YlZK(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(YlZQ c args(Qch.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlYr _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc Qdpo.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YlZK(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YlZR z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(YlbK _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
Lemma start_row:settled asb x 0 rate startb YlbH.
Proof.
apply(YlbJ asb x least_rate(N.le_refl _));intros s R.
destruct(YlZK(strlit "idx_start_account")startb _ x s start_closed start_scope(proj1 start_own)(proj2 start_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
exact(YlbL z _(Sites c z L)eq_refl eq_refl eq_refl eq_refl).
Qed.
  Definition row_site(f:mlstring)(args:list(exp 64)):option N:=if bool_decide(f=strlit "memeq")then match args with[Var Local _;Var Local _;panLang.Const w]=>if w2n w=?32 then Some Qdpo.eq_fee else None|_=>None end else if bool_decide(f=strlit "add_balance_change")then Some YlYh else if bool_decide(f=strlit "add_nonce_change")then Some nonce_fee else if bool_decide(f=strlit "add_code_change")then Some YlYh else if bool_decide(f=strlit "bal_remove_change")then Some drop_fee else if bool_decide(f=strlit "idx_start_account")then Some YlbH else if bool_decide(f=strlit "get_code")then Some Qdpo.code_fee else None.
Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(Qdpo.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl6o;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact start_row|assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Definition row_open:list mlstring:=[].
Definition row_cost:=Qdou.site_quote least_rate Qdny.scan_quote row_open(fun _=>None)row_site 60 asb.
Definition row_fee:N:=Eval vm_compute in match row_cost with Some n=>n|None=>0 end.
Lemma row_cost_ok:Qdou.site_quote least_rate Qdny.scan_quote row_open(fun _=>None)row_site 60 asb=Some row_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma no_rows {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->(fun _:mlstring=>@None N)f=Some n ->YbF 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Local Opaque Qdou.site_quote Qdny.scan_quote least_rate row_fee YcB row_site.
Theorem YlbN {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->YlaD y) ->settled asb x 0 least_rate asb row_fee.
Proof.
intros Mx Facts.
exact(Qdou.YlZ3 asb x 0 least_rate Qdny.scan_quote row_open(Qdny.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx(fun q y L=>proj1(Facts q y L))(fun q y L=>proj2(Facts q y L)))60 asb row_fee row_cost_ok).
Qed.
Lemma YlbO {F}(x:state 64 F)C:least_rate<=C ->mapped x ->(forall q y,lreach asb x q y ->YlaD y) ->settled asb x 0 C asb row_fee.
Proof.
intros Le Mx Facts.
pose proof(YlZ5 asb x least_rate C asb row_fee 0(YlbN x Mx Facts)(Yl4y asb QGR.Ykvw)Le)as Z.
rewrite N.mul_0_r,N.sub_0_r in Z;exact Z.
Qed.
Print row_fee.
End Qdpq.
Module Qdpr.
Import Qcmb Qcb QaJ Qcmt Qciu Qcmc Qcms QZW Qlz Qcmu Qns Qmi Qbj Qak Qac QDb QTu QuS QIg QfD QUN Q9G Qfk Qaj QQ QOy QOk QMh QuX QcnT QcnU QMq Qsf QXg QLt Qtf Qaa Qar.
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
Import QVS QXX Qcx.
Import Qdr QE3.
Import Qb7 QcR Qqx QRy QCv QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QbW QQf QXq Qa7.
Import QL9 QUD.
Import QaC Qew Qat QfA QbS Qan QgI QAg Qa9 Qai QG Qay Qd2 Qau QaT Qae QYk QN QT QJ QaP QcA QbT Qao QY Qab Qeg QeF Qcmb Qcb QaJ Qcmt Qciu Qcmc Qcms QZW Qlz Qcmu Qns Qmi Qbj Qak Qac QDb QTu QuS QIg Qaa QfD QUN Q9G Qfk Qaj QQ QOy QOk QMh QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qar.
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
Import QaC QcC Qb7 QbW Qew Qat QfA QT QbS Qan QgI QAg Qa9 QcR Qai QJ Qab Qqx QrH QQy QA8 QRy QNn QBi QCv Qk3 QN Qau QG Qay QAj QcA QbT Qae Qd2 QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QQf QXq Qa7 QL9 Qdr Qcx.
Import QE3 QVS QUD QXX QaT QUE Qtm Qfk QrH Qun QY Qab Qae Qau QbW Qk3 QeF QPq QI2 Qcon Qd0e QYk QNn QET Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QfA Qda0 QdZx.
Import Qdom QgI SiteTracker.
  Import Qdon QdpG.
Theorem YlbP packet input ctxt s0 fuel(sys en b first_head:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag sys ->reached Yag sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjWt packet sys out en b bs pl rows n bo arr) ->YdQ start en bs arr ->YlaE lower first_head.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 NibOrder Sponge PL Key BO Bound BA Prior Sites Cached hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJL start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivK start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(Yay _ _ _ _ Visit);pose proof(YlYN _ _ _ _ Rows);pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia. }
destruct(Yiva start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivb ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YMT _ _ _ Code Route key J).
exact(YMT _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yix2 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Yivc start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybt=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybt=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Yiwx sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Yix3 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yoe tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y53 tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivj sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(Yiwz sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y4V sys b(YBp sys en b AcOrigin(YEg en b Frame))Origin Pair0)as Pair.
destruct(Yix4 sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdF b dir(YiK c l))by(intros c l[]).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(YpV en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Ygt pl bo a ->Yfd region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfd;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct Init as(X0&_&Reg0&Mk0).
destruct(YlYO _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(YlYP input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(YlaF input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly KB Hi Rx).
Qed.
End Qdpr.
Module Qdps.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qak Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x.
Open Scope N_scope.
Import Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qai QeF Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QN QG Qak Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QZ4 QdPn QdPr QdPp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ4 QfA.
Import SiteTracker Qdom Qdoy Qu7.
Import Qdp0 Qdon QdpG Qdpr.
  Lemma YlbQ {F} c(y:state 64 F):YlaD(YdX c y) ->YlaD y.
Proof. intros(A&B);exact(conj(YlZE c y A)(YlaG c y B)). Qed.
Definition YlbR {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YjU s(While outer_guard YcB)u ->Yl u=Yl s ->YlaE lower u.
Lemma YlbS {F} c(s:state 64 F):YlbR c(YdX c s) ->YlbR 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(YlbQ c).
refine(H(YdX c u)(Yju c _ _ _ _ R)E(YdX c hd)(more_rows c _ _ _ _ Rows)w r(YdX c v)_ Nz _ _ Cont _ q _ _).
- unfold YdX;rewrite eval_set_clock;exact G.
- unfold YdX;cbn;lia.
- rewrite YkMW by exact Ck;apply Y1F;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold YdX;cbn;lia.
- rewrite YkMW by exact Ck;exact(YlZD c _ _ _ _ L).
Qed.
Theorem YlbT input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMY start lower ->forall sys(s:S),reached QG.entry_call start Yag sys ->reached Yag sys YjU s ->YlbR(lower+1)s.
Proof.
intros D start U P Scans sys s Root At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Tz:lower+1<=clock fh)by(pose proof(YlYN _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3;pose proof(Yay _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(Yx7 input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdQ start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJL start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(YjIE start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YZS out start sys o inc inc bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(YlbP out input ctxt s0 k sys inc b fh bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before hd Rs ww rr vv Gg Nz Ck Ev Cont Late).
intros o Init To;exact(YZS out start sys o inc b bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected(YjWy out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem YlbU:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys YjU s ->YlbR 0 s).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 1 _ YcE)(Ymk 1 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+1)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(YkMa input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YlbS 1 z(YlbT input ctxt s0(k+1)0 D U1 P1 Scans(YdX 1 sys) (YdX 1 z) (Yju 1 _ _ _ _ Root) (Yju 1 _ _ _ _ At))).
Qed.
End Facts.
End Qdps.
Module Qdpt.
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
Import QU QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QiW.
Import QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 QcL Qac QdPm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKl QdPr.
Import HostMemory.
Import Qgr IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QGR Qdom Qdp3 Qdps Qdpn Qdpq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Local Opaque least_rate.
Definition low_price m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((account_row_price+YF account_loop+(YF account_loop+row_fee)*m)+tail))))).
Local Opaque row_fee account_row_price.
Theorem low_counted {F}(C:N)(s:state 64 F)tail tx acc m:least_rate<=C ->mapped s ->has_heap s ->YlbR 0 s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yao s tx 16 acc ->Yao s acc 24 m -> (forall z,reached YjU s YbH z ->mapped z ->has_heap z ->Yeh C z YbH tail) ->Yeh C s YjU(low_price(w2n m)tail).
Proof.
intros LeC M H Known Ts Slot Cell Tail;unfold low_price.
pose proof(reached_root YjU s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YF YjU)with(YF(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTy))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTy in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Ykvy y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yao z acc 24 m)by exact Cell.
replace(YF YNU)with(YF(Dec(strlit "cap")One(Ye5Y(strlit "aw"))Y86))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YJY z _ acc m c Az Cz Vc)as ->.
rewrite Ykvx in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Y0K C u _ _ _(YlZW C account_row_price YjU s u(strlit "i")(strlit "cap")YcB row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Ys1 C _ _ _ _ Ykvw(YdP _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(YlbO(dec_clock st)C LeC Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbH)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Qdpt.
Module Qdpu.
Import QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf QXg QLt Qtf.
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
Import Qag QCx.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qb0 Qqx QRy QXE QQy QNn Qm9 QA8 QkZ QWD QVE QBi QrH Qk3 QAj QXq Qa7.
Import QL9 QUD.
Import Qat QXf QfA Qan QJv QgI Qai QGZ QG Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qb7 Qat QfA QT Qan QJv QgI Qai QJ Qb0 Qab Qqx QrH QQy QA8 QGZ QRy QNn QBi Qk3 QN Qau QG QAj QcA QbT Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr.
Import QE3 QVS QUD QXX QXf QaT QUE Qtm Qh6 QrH Qag Qaf QY Qab Qae Qau Qk3 QPq QI2 Qcon Qd0e QYk QNn QET Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QfA Qda0 QnX Qcnl QdJ0 QcA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdZx.
Import SiteTracker Qdom.
Import Qdon QdpG.
Theorem YlbV input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->YkPO start sys out en packet bs pl rows n bo arr ->YlaE lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(YlYO _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(YlYP input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(YlaF input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly ltac:(now rewrite G)Hi Rx).
Qed.
End Qdpu.
Module Qdpv.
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
Import QT QJ QbX QQ Qai Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QJ QQ QbT Qaf Qai Qof QUp QaP QcH Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC QQ Qai Qaf QJ Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QZ4 QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qai QbV QbT Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL QdPp QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab QxI Qaf QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp QdTh QdaA Qda4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QZ4 QfA SiteTracker Qu7.
Import Qdom Qdon Qdoy Qdoz Qdp0 QdpG Qdpu Qdps.
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbO start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem YlbW sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YjU s ->YlbR(lower+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:lower+1+1<=clock fh)by(pose proof(YlYN _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yab _ _ _ D)as Base.
destruct(YlZA sys0 s(YJ _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(YkPR input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(YlbV input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Facts hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem YlbX:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YjU s ->YlbR 0 s).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(YlbS 2 s(YlbW input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 s) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ At))).
Qed.
End Facts.
End Qdpv.
Module Qdpw.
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
Import QT QN QJ QbX QQ Qc4 QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ QbX QZ Qae Qad Qab QiG Qat QHG QaN.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QU Qof QUp QZ QaP Qhi Qeg.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QU QqC QQ QJ QN Qau QG Qae.
Import HostMemory.
Import QaK Qau Qa7 QZ QaP QaN QJ Qab QQ Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaQ QaT Qau QaL QdCC Qwh QdIa QdIb QCH Q56 QwX Qtr Qvp QdIl QdPn QdIm QX9.
Open Scope N_scope.
Import Qjj Qa7 Qae QaK QdPo Q0x.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Import QdPp Qc6 Qes QIg Qbi QdoR QdoP QdoQ Qdnz.
  Definition pair_at {F}(low:N)(sys z:state 64 F):Prop:=exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yao z tx 32 out/\Yao z out 24 c/\ w2n c<=1966078/\room z+160+128*w2n c<=room sys/\ forall st,reached YbH z Ygz st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yao st ptr 24 d/\128*w2n c+144*w2n d<=251658240/\room z+128*w2n c+144*w2n d<=room sys.
Lemma YlbY {F}(s u:state 64 F)hp h0 r q(lo:N):table_stride r=24 ->Ybj s hp r ->Ybj u h0 q ->Yav q=32 ->Yau(YV q)r ->lo<=w2n hp -> (forall b n,YV r b n ->lo<=w2n b/\w2n b+n<=w2n hp) -> (forall b n,YV q b n ->lo<=w2n b/\w2n b+n<=w2n hp) ->exists c d,Yj s(Yq r)24=panSem.Word c/\Yj u(Yq q)24=panSem.Word d/\memaddrs u(Yq q+n2w 24)%w/\ lo+128*w2n c+144*w2n d<=w2n hp.
Proof.
intros Width R Q W Apart Order Br Bq.
destruct(Ykvn s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(Ykvn u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Cn|split;[exact Dd|]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q))by exact(Ykvo _ _ _ Pr Pq(YlXk r q Apart)).
pose proof(Ykvl _ _ lo(w2n hp) (le_n _)Order Pairs(fun x I=>match List.in_app_or _ _ _ I with or_introl J=>match Ykvm r x J with ex_intro _ b(ex_intro _ n(conj Seg E))=>eq_ind_r(fun y=>0<snd y/\lo<=fst y/\fst y+snd y<=w2n hp) (conj(eq_ind x(fun y=>0<snd y)(proj1(Ir x J))_ E) (Br b n Seg))E end|or_intror J=>match Ykvm q x J with ex_intro _ b(ex_intro _ n(conj Seg E))=>eq_ind_r(fun y=>0<snd y/\lo<=fst y/\fst y+snd y<=w2n hp) (conj(eq_ind x(fun y=>0<snd y)(proj1(Iq x J))_ E) (Bq b n Seg))E end end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(Yc9(table_arrays_at q)+1)Wd)as Mq.
clear -Sum Mq Hc Hd Order;lia.
Qed.
Lemma YlbZ(initial sys z:S)bs tx msg fence first owns h0 outer sources low:mapped initial ->reached QG.entry_call initial YbH z -> (forall h,Yn sys h ->w2n h<=w2n tx) ->w2n tx+72<=w2n(Yq outer) ->YZ z bs tx msg fence first owns ->(forall p k,Ydd sources p k ->owns p k) -> (forall p k,Ydd sources p k ->w2n tx+96<=w2n p) ->YhW z tx h0 outer sources -> (forall st,reached YbH z Ygz st ->low<=clock st ->(exists X,YhC st h0 sources X) /\Yj4 z st tx) ->pair_at low sys z.
Proof.
intros M Root Limit Floor Tabs Cover High Dir All.
destruct(delta_from_directory sys z bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir)as(tx1&out&c&Ts1&Slot1&Cell&Took).
pose proof Dir as(Ts&Slot&_);rewrite Ts in Ts1;injection Ts1 as<-.
pose proof Tabs as(hp&old&fresh&warm&Hp&_&Cap&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&_) &ND&Fit).
destruct(YlXo z tx old fresh warm Fresh ND)as(a&r&_&Ir&_&_&_&Sr&Width).
destruct(Rdy r ltac:(apply List.in_or_app;left;apply List.in_or_app;right;exact Ir))as(Rr&Away).
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
pose proof(proj2 Slot1)as So;rewrite(proj2 Sr)in So;injection So as Eo.
rewrite<-Eq in Floor.
assert(Few:w2n c<=1966078).
{ destruct(QdoR.single_entries z hp r Width Rr)as(c0&Cc&_&Le).
pose proof(proj2 Cell)as C2;rewrite<-Eo,Cc in C2;injection C2 as<-;exact Le. }
exists tx,out,c;split;[exact Ts|split;[exact Slot1|split;[exact Cell|split;[exact Few|split;[exact Took|]]]]].
assert(Br:forall b n,YV r b n ->w2n tx+72<=w2n b/\w2n b+n<=w2n hp).
{ intros b n Seg;pose proof(YnM z hp r b n Rr Seg);split;[lia|].
destruct Rr as(Base&Key&Wide&Cont).
exact(proj2(proj2(YcF z hp _ _ _ _ Cont Base Wide b n Seg))). }
assert(Order:w2n tx+72<=w2n hp).
{ destruct(Br(Yq r)88 ltac:(unfold YV,Yth;left;split;reflexivity));lia. }
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeMS YbH initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNP en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkMl initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Own:forall b n,YV q b n ->Ydd sources b n)by(intros b n J;exact(ex_intro _ q(conj I(conj Wd J)))).
assert(Apart:Yau(YV q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(Own b len J))Seg)).
assert(Bq:forall b n,YV q b n ->w2n tx+72<=w2n b/\w2n b+n<=w2n hp).
{ intros b n J;pose proof(High b n(Own b n J));pose proof(Fit b n(Cover b n(Own b n J)))as(_&_&End);split;lia. }
destruct(YlbY z st hp h0 r q(w2n tx+72)Width Rr Rq Wd Apart Order Br Bq)as(c1&d&C1&Cn&Dd&Sum).
pose proof(proj2 Cell)as C2;rewrite<-Eo,C1 in C2;injection C2 as ->.
destruct(QdoR.joint_entries z st hp h0 r q Width Rr Rq Wd Apart)as(c2&d2&E1&_&E2&_&Whole).
rewrite C1 in E1;injection E1 as<-;rewrite Cn in E2;injection E2 as<-.
exists ptr,d;rewrite<-Ad in*;split;[exact Ptr|split;[split;[exact Dd|exact Cn]|split;[exact Whole|]]].
unfold room,Yru,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;clear -Sum Limit Cap Order;lia.
Qed.
End Qdpw.
Module Qdpx.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN Qgr QjT Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe QdPq.
Import QdWo IRPreSettled.
Import words alignment.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN Qgr QcL Qwz QbY QiW QDX.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import QdZw Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4 QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ Qe7 QiW QfA QcN Qgr QjT Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT Qap QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPq QdPr.
Import QcN Qgr QjT IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdPq QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcN QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdo2.
Import QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 Q0x.
Open Scope N_scope.
Import QdoO QdoS QdoU QdoV Qdoc Qdoj Qdoa.
Import QdoO Qdob Qdoa QdoZ Qdp1 Qdp0.
Open Scope N_scope.
Import Qdp8.
  Local Abbreviation least_rate:=Qdpn.least_rate.
Local Abbreviation low_price:=Qdpt.low_price.
Definition Ylba terminal:N:=terminal+row_fixed+(YF YMV+Y4n)*1747626+Y4n*1966078+tail_cost 0 0 0+(YF outer_loop+row_fixed)*1966078.
Definition system_from terminal:N:=low_price 0 0+Ylba terminal+YlXz.
Eval vm_compute in(system_from economical_price).
Eval vm_compute in Y4n.
Lemma Ylbb e L:e<=19*L+300000 ->L<=6291456 ->e<=Y4n.
Proof. intros;change Y4n with(19*6291456+300000);lia. Qed.
Local Opaque Qdpt.low_price Ylba YlXz YlY0 Y4n YlZy system_from YlY2.
Section Systems.
Context(C low extra terminal flat:N)(short:N ->N).
Hypothesis Least:least_rate<=C.
Hypothesis Rates:low+extra<=C.
Hypothesis Flat_top:flat<=Y4n.
Hypothesis Short_top:forall L,short L<=19*L+300000.
Hypothesis Any_round:covered_starts(fun _ _ s0 k=>YbF low QG.entry_call(set_clock k s0)Yh0 terminal).
Hypothesis Flat_round:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z ->settled YbH z low extra Yh0 flat).
Hypothesis Short_round:forall L,covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z -> (forall q y,List.In q YAX ->reached YbH z q y ->Qdof.YlY9 L y) ->settled YbH z low extra Yh0(short L)).
End Systems.
End Qdpx.
Module Qdpy.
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
Import QT QN QJ QbX QQ Qc4 Qak QY QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN Qak QG QT QN QJ QQ QbT Qof QUp QaP QcH Qhi Qeg QcA Qhl Qj0 Qad Qae QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC QQ QJ QN Qau QG Qae.
Import HostMemory.
Import QaP QcA Qab QbT Qad Qw9 QiG QzE QaN QQ QbO QJ QN QG Qak Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QZz QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaQ Qa0 QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm QMW Qa7 Qae QaK Qu7 Q0x QdPp Qc6 Qes.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qak Qe7 QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x QMW QaK Qad QdPt QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp QdS QdTe QdPu QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yao b tx 16 acc/\Yao b acc 24 c/\w2n c<=2097152/\ room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(YdX c sys)(YdX c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yn sys h ->w2n h<=w2n tx) ->Yb6 b tx ->YZ b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YAg _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yao b tx 16(Yq r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yq r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yq r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,Yru,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkMY start lower ->forall sys inc(b:S),reached QG.entry_call start Yag sys ->reached Yag sys Yba inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YJL start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YZS out start sys o inc b bo arr pl rows n bs cell M(Yab _ _ _ D)Root State Places Init Route Selected(YjWy out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys Yba inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 1 _ YcE)(Ymk 1 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+1)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(YkMa input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(YdX 1 sys)(YdX 1 inc)(YdX 1 b) (Yju 1 _ _ _ _ Root) (Yju 1 _ _ _ _ Route) (Yju 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End Qdpy.
Module Qdpz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QU QqC QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qap QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QcL QdPm QdPp QdTe Qc6 QdPq.
Import IRPreSettled Qda3.
Import words alignment.
Import QU QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap FrameIterationWork QJ.
Import QaN QU QdW Qfc Qii Qf5 QnI QdJL Qgr Qc6 QcL Qwz QbY QiW QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import QdZw Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qap QQ Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ QQ QU Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QU QqC QQ QJ QN Qau.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QU QT Qap QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QcL QdPm QdPp QdPq QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdPq QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp.
Import QdXG IRPreSettled Qda3.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 QaK Q0x.
Open Scope N_scope.
Import QdoO QdoS QdoU QdoV Qdoc Qdoj Qdoa Qda3.
Import QdoO Qdob Qdoa Qdp1 Qdp0.
Open Scope N_scope.
Import Qdp8.
Import Qdpw Qdpx.
    Definition list_slope:N:=102689282126.
Lemma square_bound(x y:N):4*(x*y)<=(x+y)*(x+y).
Proof.
destruct(N.le_ge_cases x y)as[L|L];[replace y with(x+(y-x))by lia;generalize(y-x)|replace x with(y+(x-y))by lia;generalize(x-y)];intro d;ring_simplify;nia.
Qed.
Lemma list_trade s e:40*e+19*s<=19*251658240+16000000 ->s*e<=73728*list_slope.
Proof.
intro H.
pose proof(square_bound(40*e) (19*s))as B.
pose proof(N.mul_le_mono _ _ _ _ H H)as T.
replace(4*(40*e*(19*s)))with(3040*(s*e))in B by ring.
unfold list_slope;lia.
Qed.
Lemma list_product m c d L e:128*m+144*c<=d ->128*m+144*c+40*L<=251658240 ->e<=19*L+400000 ->e*(m*c)<=list_slope*d.
Proof.
intros D Heap Cost.
set(s:=128*m+144*c)in*.
pose proof(list_trade s e ltac:(lia))as Price.
pose proof(square_bound(128*m)(144*c))as P.
replace(4*(128*m*(144*c)))with(73728*(m*c))in P by ring.
apply(N.mul_le_mono_pos_l _ _ 73728 ltac:(lia)).
rewrite(N.mul_comm e),N.mul_assoc.
eapply N.le_trans;[apply N.mul_le_mono_r;exact P|].
change(s*s*e<=73728*(list_slope*d)).
rewrite<-N.mul_assoc,(N.mul_comm s(s*e)),N.mul_assoc.
exact(N.mul_le_mono _ _ _ _ Price D).
Qed.
  Definition list_unit:N:=Eval vm_compute in(YF outer_loop+row_fixed+Y4n)/128+1.
Definition list_inner:N:=Eval vm_compute in(YF YMV+Y4n)/144+1.
Definition Ylbc terminal:N:=terminal+row_fixed+tail_cost 0 0 0.
Definition Ylbd:N:=Eval vm_compute in list_unit+list_inner+list_slope.
Print Ylbd.
Lemma affine_parts m c d a b i j:128*m+144*c<=d ->a<=i*128 ->b<=j*144 ->a*m+b*c<=(i+j)*d.
Proof.
intros D A B;rewrite N.mul_add_distr_r.
apply N.add_le_mono.
- eapply N.le_trans;[apply N.mul_le_mono_r;exact A|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
- eapply N.le_trans;[apply N.mul_le_mono_r;exact B|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
Qed.
Local Opaque Y4n list_unit list_inner list_slope.
Lemma tail_arith a b g h i j k l p q r:a<=b+g+h ->i<=j+k ->g+l+k<=p ->h<=q ->r+i+l+a<=r+j+b+(p+q).
Proof. lia. Qed.
Lemma tail_linear terminal e m c d:128*m+144*c<=d ->e<=Y4n -> (YF YMV+e)*(m*c)<=list_slope*d ->YlZy terminal e m c<=Ylbc terminal+Ylbd*d.
Proof.
intros D E P;unfold YlZy;pose proof(YlZx e m c)as T.
assert(Row:row_cost e c<=row_fixed+(YF YMV+e)*c).
{ unfold row_cost,row_fixed,Ykvd;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:YF outer_loop+row_fixed+Y4n<=list_unit*128)by(vm_compute;discriminate).
assert(B:YF YMV+Y4n<=list_inner*144)by(vm_compute;discriminate).
pose proof(affine_parts m c d(YF outer_loop+row_fixed+e) (YF YMV+e)list_unit list_inner D ltac:(lia)ltac:(lia))as K.
unfold Ylbc.
change Ylbd with(list_unit+list_inner+list_slope).
rewrite(N.mul_add_distr_r(list_unit+list_inner)).
rewrite(N.mul_add_distr_r _ e m)in K.
exact(tail_arith _ _ _ _ _ _ _ _ _ _ _ T Row K P).
Qed.
Lemma Ylbe(sys z:state 64 HostMemory.HostMemory)C d terminal flat(short:N ->N):flat<=Y4n ->(forall L,short L<=19*L+300000) ->mapped z ->has_heap z ->pair_at 0 sys z ->YlYB z 0 0 ->room sys<=room z+d ->YbF C YbH z Yh0 terminal ->normal_paid C YbH z Yh0 flat -> (forall L,(forall q y,List.In q YAX ->reached YbH z q y ->Qdof.YlY9 L y) ->normal_paid C YbH z Yh0(short L)) ->Yeh C z YbH(Ylbc terminal+Ylbd*d).
Proof.
intros Flat_top Short_top M H(tx&out&m&Ts&Slot&Cell&Few&Le&All) (tx1&sources&Cz& (out1&m1&D&Ts1&Slot1&Cell1&Le1&Top&Peak&Counts) &Compact)B Term Normal Short.
rewrite Ts in Ts1;injection Ts1 as<-.
pose proof(proj2 Slot1)as O;rewrite(proj2 Slot)in O;injection O as<-.
pose proof(proj2 Cell1)as Read;rewrite(proj2 Cell)in Read;injection Read as<-.
set(c:=N.min D((d-128*w2n m)/144)).
assert(Cbound:128*w2n m+144*c<=d).
{ pose proof(N.Div0.mul_div_le(d-128*w2n m)144);unfold c;lia. }
assert(Actual:forall st,reached YbH z Ygz st ->0<=clock st ->exists ptr a,Ya st(strlit "inner")ptr/\Yao st ptr 24 a/\w2n a<=c).
{ intros st R L.
destruct(All st R L)as(ptr&a&P&Sd&_&S).
destruct(Counts st R L)as(ptr1&a1&P1&Sd1&N1).
unfold Ya in P,P1;rewrite P in P1;injection P1 as<-.
pose proof(proj2 Sd1)as T;rewrite(proj2 Sd)in T;injection T as<-.
exists ptr,a;split;[exact P|split;[exact Sd|]].
apply N.min_glb;[exact N1|apply N.div_le_lower_bound;lia]. }
destruct(N.eq_dec D 0)as[Zero|Pos].
- refine(Y0K C z _ _ _(YlZz C terminal z flat tx out m c M H Ts Slot Cell Actual Term Normal)_).
apply tail_linear;[exact Cbound|exact Flat_top|].
assert(c=0)as ->by(unfold c;lia);rewrite !N.mul_0_r;apply N.le_0_l.
- set(L:=YlY2 0(w2n m)D).
specialize(Short L(fun q y I R=>Compact _ _ _ _ Cz(proj2 Slot)(proj2 Cell)Peak Pos q y I R(N.le_0_l _))).
refine(Y0K C z _ _ _(YlZz C terminal z(short L)tx out m c M H Ts Slot Cell Actual Term Short)_).
apply tail_linear;[exact Cbound|exact(Ylbb _ L(Short_top L)(list_top _ _ _))|].
refine(list_product _ _ _ L _ Cbound _ _).
+destruct(proj1 Peak)as[Zero|[Heap _]];[contradiction|].
unfold L,YlY2;rewrite(proj2(N.eqb_neq _ _)Pos).
pose proof(N.Div0.mul_div_le(251658240-128*0-128*w2n m-144*D)40);unfold c;lia.
+pose proof Yla1;pose proof(Short_top L);lia.
Qed.
End Qdpz.
Module Qdq0.
Import QLt Qtf QCe QyE QZ Qar.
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
Import QhU Qag Qaf QY QIg.
Import QVS QXX.
Import Qns Qdr QE3 Qtf.
Import Qb7 QcR Qb0 Qqx QeG QRy QCv Quu QcA QbT QXE QQy QNn Qm9 QA8 QcC QkZ QWD QVE QBi QrH Qk3 QAj QyE QXq QzN Qa7 Qcy QLt Qlz QL9 QUD QCe QaC Qew Qat QfA QT QbS Qan QgI QAg Qa9 Qno Qai QJ Qab QGZ QaQ QN Qar QG Qay QwL Qvp Qtr QwX QfD Qd2 QJo Qcv Qau QZ QaT QU QYk Qbi QeY Q6V QUN QdV.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXg Qd2j Qd2w QcnT QcnS.
  Import QiW Qd37 QdIf QdIj Q6l.
Import Qdog Qdof Qdoa QdoQ QdZw.
Definition compact_at {F}(mid:state 64 F)tx sources lower:=forall a outtab m D,charged mid a ->Yj mid tx 32=Word outtab ->Yj mid outtab 24=Word m ->YlY3 F sources a(w2n m)D ->D<>0 ->forall q inner,List.In q YAX ->reached YbH mid q inner ->lower<=clock inner ->YlY9(YlY2 a(w2n m)D)inner.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdI(YdB arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YCS item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,mid) ->reached Ybp b YbH mid ->let High:=YdI(YdB arr)item in Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YOS arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yj mid tx 32=Yj b tx 32/\YnW b mid tx/\YhW mid tx h0 outer sources/\ YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) /\ (forall p k,Ydd sources p k ->w2n packet+96<=w2n p) /\ compact_at mid tx sources lower/\ forall inner,reached YbH mid Ygz inner ->lower<=clock inner -> (exists X,YhC inner h0 sources X) /\Yj4 mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNE input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&SnapOuter&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydd sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _(YJ _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yd6 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(Yjif bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydd sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(YnM tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcF tailfin h0(Yq r) (Yav r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YH8 mid bs tx msg fence first owns Q Src _ _).
- exact(YixG mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yet mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdF mid dir(YnN Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Yxo mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixF b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixe b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact(proj1(proj2(proj2 SnapOuter)))|];split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|split;[intros p k J;exact(proj1(SrcSpan p k J))|]]].
assert(NibOrigin:FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Yks input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBU pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBU pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfd owns lo bs arr buf a).
{ intros a J;refine(Yixg bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)Ybp b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya5 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
split.
2:{
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjjP mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply Yjic;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap]. }
unshelve epose proof(QdZz.site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjjP mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply Yjic;lia. }
intros a tab m D1 Charge Slot Count Peak Short q y Iq Ay Cy.
destruct(Loop q y Iq Ay Cy)as(((X1&T1&W1&RowsI&_& (Hist&_) &_) &_) &_).
exact(YlYA mid y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns sources h0 X1 a tab m D1 T1 W1 RowsI Hist(proj1 Directory)Charge Slot Count Peak Short).
Qed.
End Qdq0.
Module Qdq1.
Import QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf QXg QLt Qtf QZ.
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
Import Qag QCx.
Import QVS QXX.
Import Qdr QE3.
Import Qb7 Qb0 Qqx QRy QXE QQy QNn Qm9 QA8 QkZ QWD QVE QBi QrH Qk3 QAj QdS QXq Qa7.
Import QL9 QUD.
Import Qat QXf QfA Qan QJv QgI Qai QGZ QaQ QG Qvp Qtr QwX Qau QaT Qae QYk QN QT Qaf QJ QaP QcA QbT Qao QY Qab Qeg QTP Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu QuS QIg QfD Q9G QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qb7 Qat QfA QT Qan QJv QgI Qai QJ Qb0 Qab Qqx QrH QQy QA8 QGZ QRy QNn QBi Qk3 QN Qau QG QAj Qvp Qtr QwX QcA QbT Qae QdS QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr.
Import QE3 QVS QUD QXX QXf QaT QUE Qtm Qh6 QrH Qag Qaf QY Qab Qae Qau Qk3 QPq QI2 Qcon Qd0e QYk QNn QET QaQ Q6e.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qvp Qtr QwX QiW QfA QdIk QnX Qcnl QdJ0 QcA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdPp Q6l QdoT Qdq0.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Yba en ->reached Yba en Ybp b ->Yl b=Yl en ->reached Ybp b(While outer_guard YcB)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard YcB,first_head)=(None,z) ->lower<=clock z ->reached Ybp b YbH z ->YkPO start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,(forall h,Yn sys h ->w2n h<=w2n tx) /\w2n tx+72<=w2n(Yq outer) /\Yb6 b tx/\(forall p k,Ydd sources p k ->w2n tx+96<=w2n p) /\FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\YnW b z tx/\YhW z tx h0 outer sources/\ (exists owns,YZ z bs tx msg fence first owns/\ (forall p k,Ydd sources p k ->owns p k)) /\ compact_at z tx sources lower/\ forall inner,reached YbH z Ygz inner ->lower<=clock inner -> (exists X,YhC inner h0 sources X) /\Yj4 z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YT0 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Y0q sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(Qdq0.site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Outer0&Fields0&Dir0&Rt&High0&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split;[apply(Fields(Build_record_table 32 20 24 8));[unfold Qa0.tx_rows;cbn[List.In];tauto|change(Yj b tx 32=panSem.Word(Yq outer));rewrite<-Outer0;exact(proj2(proj1(proj2 Dir0)))]|split;[exact Fields|split;[intros p k J;pose proof(High0 p k J);lia|]]]];split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qdq1.
Module Qdq2.
Import Classical.
Import Ast HostMemory.
Import Que Qw9 Q1R Q2u QWS QFP QYu Q1o Q2I QA1 QDa Q2t QHn QjQ Q1w QTd QnN Q4n ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3b Q17 QjA Q3Q QTR Q4V Qzg QvO Qzh Q4A Q4G QD1 Q4z Q1b Q36 QVt QHI.
Import Q46 Q5s Q4x Q22 QER Qyl QQg QSP QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe.
Import SourceSemantics.
Import finite_map.
Import QZh Q6y Q8m QXi QaBZ QaYA QasP Q8U Qa0a Q0y Qa0y QasI Qqm QaZt QaY7 QaoF.
Import words alignment.
Import Qci1 Qciv Qciu Qciw Qcj3 Qcnj Qcnk.
Import Base.
Import Qb8B QW2 Qchp QcqW Qai5 QavT Qazl Qazm Q5G Qgv QtE QQm Qb0z QcYT QcYU QYQ QcoY QN1 QJW QNW Qb0y Qcef Qceg QsD Qsc Q8b QcfU QcfT QcfS QcfK QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT Q8L Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc QcWl Q7t QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QcY9 QcYm Q75 QcZK QX6 QcY8 Qxp QbE7 QbB3 QbB0 QbB2 Q9b QbQi QPW QZB Q8q QbBW QbBX QbBZ Q92 QUQ QbQd QbQe QbQf QbQg QbQh QPa QAD Q5S Q1p QZE QFK Qxe Q8S QdP Qp5 QnV QK1 QIs QCE QuM Qjf Qe7 QSX QfC QlW MessageFields QIH QJd QRx QUR QAk QV5 Qaqp QGW Q4O QyQ Qvv QPh QDw Qwf Q8C Qzw QbOW Qbgd QbsK QbsZ QD2 QbRT Q50 QT1 QW0 Qxk QUp QBb Qfp QTO QqB QcZN Qbsb QbsM Qbge Q9c Qbiu QbRh QP5 QcWq Qn2 Qbsa QbsN QcWr Qbgf QcQk QcQb Q8M Qji QpX QyY Qb5f Q9O Q9u Qb5g Qb5h Qfx Qkc Q2i.
Import QQ3 QTG Qke RunInvCont QKw Qhl QhK QIc QKG QKo QrT QDB QwG QDv QGM QCH LowCells QJn QJ9 QLd QKk QuJ QEz QDu QK5 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QnJ QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qsa Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QAA QEL QJg QKl QDC RmdEffect ShaEffect QOC QIm QOf QCz QHq Qkq Qkz QvH QDr QLG QCA Qww Qm6 FirstDirectRows Qnr Qha QEc QSz QjZ QRp QRT QcK Qdu Qbs QbY QuP QE7 SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qo0 CoreSites3 Qro Qj6 QIe LinDom LinRel QEg QPR SiteTracker QbR1 QRs QiV Q73 QbRb QO2 QPC Qof Qsu QbJ QBm Qr6 Qj5 QUU QEN Qada Qer Qom QaMh Qzs QCy QAm QbLX QcZO Qt4 Qao QtQ Qgi Q2S QAZ Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qjv QkI QgA QfJ QmF QgG QpW Qkn BBPc BBJump BBSwap Qet Qkh Qg1 Qsd Qht QoW Qmo QSD Qco0 Qco1 QtF Qco3 Qco4 FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1 Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp BBCopy QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF QJX Q6D Q8A.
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
Import Qc3f QSE QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Qc3e QkH QiG Q6c QUK QTv Q5I Qcpa Qcpb QZs QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qgj QgK QaX Qdh QgU Qgb Qb2 Qgd QfG Qfq Qbb QBq QhS Qms Qhi Qgq Qj0 Qh8 QKQ QYx QY3 QZk QOS QZu QZJ QbX QaJ QdT QaP Qcb QEx Qiq QtL QPI QXl QZD QU1 QQE QWL Q1r Q1N QzZ QqC QQ1 Qchd QJw QaI QKZ Qcph QXm QPS QcqA Qtm Q9h QcvF QctR QcHj QcU QGd Q63 QcvA Q2M.
Import panProps.
Import QCx QXX Qns QE3 QXE Qm9 QkZ QWD QVE QXq Qcy QLt QXf Qcv QYk Q6v QS1 Q2Q Q2P Qdr Qci0 Q9x QcnW Qac Qcnh Q3J Qcj1 Qciz QTu Qcni QXg Q29 Qmi Q3w QuX Qsf Q9d QZa Qa7 QcC Qb7 Qew Qat QfA QT QU QJv Qai QJ Qab Qqx QrH QA8 QGZ QRy QBi QN Qau QG Qay QAj QfD QbT Q6M Qag Qah QQ QZ QaT QDo QeF QN3 Qtf QQy QVS QL9 QUD Qcnl.
Import Qcnm Q0r Qcnq QcnS Qc5s QcnT QcnV Qaw Qd0c Qd0d Qd0h Q6e Q5Q Q7m QUF QcvM Qh6 QcqX Qrv QTp Qdz Qk4 QcvH.
Import QOt.OpusSystemCutRun.
Import QOt.OpusSystemCutLate.
Import QOt.OpusSystemCutExtTarget.
Import QOt.OpusSystemCutEntry.
Import QrX QrO QrN QrM Qjg Q2Q Q2P Qci1 Qci3 Q8b QaT Qci4 QaR Q4U QhE Qbr Qci8 QcfU QcfT QcfK Qac QBi QZ QfA QuX Q29.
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
Import Qcy QQm QciA QcC Qew Qat QT QU Qcb Qdz Qaw Qa5 Qah QaJ QQ QbO QaI Qai QJ Qab QeF QciT Qcic QN3 QGd QGZ QDo QcU Qj1 QcF Qfp QN Qau QG Qa3 Qay Q7m QtL QTp QfD QcHj QbT Qk4 Qcnl Q0r Q9h Q5Q Qcj3 QS1 Q3J Qqx QcjB QcjH QcjI Qc9O QcjM QcjC QcjF Qcj9 Qtf Qmi QA8 QcjT QcjS QTu QAM Qns QL9 Qsf Q9G Qcnj Qcnk Qcpj Qcpk Qcpl QctK QctO QctP QaX Qb7 Qb2 QcjQ QctQ QctR QcvG QcvF Qcnt Qcph QKZ Qd0h QcvH.
Import QOt.OpusSystemCutRun.
Import QOt.OpusSystemCutLate.
Import QOt.OpusSystemCutBind.
Import Qd1Q.OpusSystemCutAreaPublication.
Import Qd1R.OpusSystemCutLaterReady.
Import Qd1S.OpusSystemCutHistoryDriverTables.
Import Qd1S.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qfq Qb8E.
Import Qd1S.OpusSystemCutFirstScan.
Import Qd1S.OpusSystemCutFirstSeed.
Import Qd1S.OpusSystemCutFirstMark.
Import QOt.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ0 QdJ1 QdJ2.
  Definition Ylbf(start sys inc:S):Prop:=exists b first,reached QG.entry_call start YaO b/\reached YaO b body first/\ Y2N Yk3 b Yoh first sys/\reached QG.entry_call start body sys/\ reached body sys YeH inc.
Definition Ylbg(start sys inc:S):Prop:=exists b,reached QG.entry_call start YaO b/\YxO Yk3 b sys/\reached YaO b body sys/\ reached QG.entry_call start body sys/\reached body sys YeH inc.
Theorem Ylbh input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YeH inc ->lower<=clock inc ->Ylbg start sys inc \/Ylbf start sys inc.
Proof.
intros D start U P Rs Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yay _ _ _ _ Seen)as Down.
assert(Late:YlF body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(YjZq sys inc _(proj1 Ms)Late)as(target&Target).
destruct(Y0u input ctxt s0 k sys lower target D Rs Target ltac:(lia)U P)as(b&Rb&Path&_).
pose proof Path as Path2;rewrite(proj1 beacon_call_shape)in Path2.
destruct(Yfye Yk3 Yoh b sys(path_mapped _ _ _ _ M Rb)Path2)as(first&Rf&_&Entry&Cases).
assert(Rf2:reached YaO b body first)by(rewrite(proj1 beacon_call_shape);exact Rf);clear Rf Path2.
destruct Cases as[->|After];[left;exists b|right;exists b,first];repeat split;assumption.
Qed.
Lemma later_merge_facts input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Yfx start(lower+1+1) ->lower+1+1<=clock inc ->Ylbf start sys inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeH inc/\YkPO start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yay _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:YlF body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjZq sys inc _(proj1 Ms)Late).
destruct(YjZp input ctxt s0 k(lower+1)D U2 P2(YwP input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaO b body sys).
{ destruct Target as(target&Target);destruct(Y0u input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(Yfl start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YFX start sys bs arr M(Yab _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YCC sys)by exact(Yj9t input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(YkPP input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YDO sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma beacon_merge_facts input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->lower+1+1<=clock inc ->Ylbg start sys inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeH inc/\YkPO start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Time(b&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yl sys=Yl b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:YlF body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhmx input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcb.Yx4 b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdQ start sys bs arr).
{ change(YdQ start(Yl sys)bs arr);rewrite Fr.
exact(Yipe input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YD bs)).
{ destruct(YecY input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(Yfl start b b2(proj1 M)Rb B2)as<-.
pose proof(Yaj _ _(proj1 Qdh.block_pointer_after_init)YaO b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(Yfl start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6A input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YCC sys).
{ apply(Yhpi input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(Yfl start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yaz sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(Yfl start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yaz(Yl sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaC b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Ya8 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yj b ws 32=Word(Yq q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:Ysy sys bs).
{ destruct(YcxJ input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(Yfl start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(Ysy(Yl sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yeyp input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(Yfl start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybt=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(Yl sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yl sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(YkPQ input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YDO sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen Scan))).
Qed.
  Theorem Ylbi input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Yfx start(lower+1+1) ->reached QG.entry_call start body sys ->reached body sys YeH inc ->lower+1+1<=clock inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\ reached body sys YeH inc/\YkPO start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Rs Seen Time.
destruct(Ylbh input ctxt s0 k(lower+1)sys inc D U P Rs Seen ltac:(lia))as[First|Later].
- exact(beacon_merge_facts input ctxt s0 k lower sys inc D U P Seeds Time First).
- exact(later_merge_facts input ctxt s0 k lower sys inc D U P Seeds Txs Time Later).
Qed.
End Qdq2.
Module Qdq3.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qe7 QbV QcN QcO Qgr Qu7 Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qai Qa7 QaP QcA Qab QbT Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN QcO Qgr QcL Qwz QbY QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX QQ Qai Qc4 QY QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QaJ QbX QiG Qat QHG QaN QG QT QN QJ QQ QbT Qai Qof QUp QaP QcH Qhi Qeg QcA Qhl Qj0 QY QBb QaI Qab Qah Qaw Qao Qfp.
Import finite_map alist.
Import QT QqC QQ Qai QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qai QbV QcA QbT Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QcA QbT QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qu7 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 Qu7 Q0x.
Open Scope N_scope.
Import QdoO QdoS QdoU QdoV Qdq1 Qdq0 Qdob Qdof Qdpw Qdpy Qdq2.
  Lemma Ylbj {F}(c:N)(sys z:state 64 F):pair_at c(YdX c sys)(YdX c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(YdX c st)(Yju c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbO start(lower+1).
Hypothesis Txs:Yfx start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Ylbk(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z,reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->reached Ybp b(While outer_guard YcB)fh ->Yl fh=Yl b ->evaluate(While outer_guard YcB,fh)=(None,z) ->reached Ybp b YbH z ->reached sys_body sys YbH z ->lower+1+1<=clock z ->pair_at(lower+1+1)sys z.
Proof.
intros Root0 inc b fh z1 Route Build Frame Visit Entry Loop Tail At Time.
pose proof(Yab _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yay _ _ _ _ Visit)as T2;pose proof(Yay _ _ _ _ Build)as T3.
destruct(Ylbi input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route ltac:(lia))as(out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys Yba inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qdq1.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&_&High&_&_&Dir& (owns&Tabs&Cover) &_&All).
refine(YlbZ start sys z1 bs tx msg fence first owns h0 outer sources(lower+1+1)M(reached_trans _ _ _ _ _ _ Root0 At)Limit Floor Tabs Cover High Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
Theorem Ylbl sys inc(b:S):reached QG.entry_call start sys_body sys ->reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->lower+1+1<=clock inc ->accounts_taken sys b.
Proof.
intros Root0 Route Build Frame Time.
destruct(Ylbi input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route Time)as(out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&_&_&_&_&_&_&_&_&Builder).
destruct(Builder b Build Frame)as(_&Fields&initialX&_&_&_&_&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Fields(proj1 Input)).
Qed.
End At.
Theorem Ylbm:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->accounts_taken sys b) /\ (forall inc b fh z,reached sys_body sys YeH inc ->reached Yba inc Ybp b ->Yl b=Yl inc ->reached Ybp b(While outer_guard YcB)fh ->Yl fh=Yl b ->evaluate(While outer_guard YcB,fh)=(None,z) ->reached Ybp b YbH z ->reached sys_body sys YbH z ->pair_at 0 sys z)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(taken_clock 2 sys b(Ylbl input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys)(YdX 2 inc)(YdX 2 b) (Yju 2 _ _ _ _ Root)(Yju 2 _ _ _ _ Route)(Yju 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail At.
refine(Ylbj 2 sys z(Ylbk input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YdX 2 sys) (Yju 2 _ _ _ _ Root)(YdX 2 inc)(YdX 2 b)(YdX 2 fh)(YdX 2 z) (Yju 2 _ _ _ _ Route)(Yju 2 _ _ _ _ Build)Frame(Yju 2 _ _ _ _ Visit)Entry _(Yju 2 _ _ _ _ Tail)(Yju 2 _ _ _ _ At) (N.le_add_l _ _))).
exact(Y1F 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End Qdq3.
Module Qdq4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC QaK Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QY QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QZ4 QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QZ4 QcL QdPm QdPp QdTe Qc6 Qka.
Import QdWo IRPreSettled.
Import words alignment.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN QcO Qgr Qc6 QcL Qwz QbY QiW QDX.
Import Qka.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import QdZw Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4 QY QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QG QT QN QJ Qaf Qof QUp QaP Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC Qaf QJ QN Qau QG.
Import HostMemory.
Import QaK Qa7 QaP Qab Qw9 QiG QzE Qaf QaN QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QY QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QZ4 QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe7 QiW QfA QcN QcO Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT Qap QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QZ4 QcL QdPm QdPp QdPr.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe Qka.
Import Qab Qaf QdPt QdQ4 QGR QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcO QcN Qfe Qdq QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdnv Qdo2.
Import QiW QfA QZ4 QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdPn QdIm.
Open Scope N_scope.
Import Qa7 QaK Q0x.
Open Scope N_scope.
Import QdoO QdoQ QdoS QdoU QdoV Qdoc Qdoj Qdoa.
Import QdoO Qdob Qdoa Qdp1 Qdp0.
Open Scope N_scope.
Import Qdp8.
Import Qdpw Qdpx Qdpy Qdpz.
  Local Abbreviation least_rate:=Qdpn.least_rate.
Local Abbreviation low_price:=Qdpt.low_price.
Definition Ylbn terminal:N:=low_price 0(Ylbc terminal).
Definition Ylbo:N:=Eval vm_compute in Ylbd+(YF account_loop+Qdpq.row_fee)/120+1.
Print Ylbo.
Eval vm_compute in(Ylbn economical_price).
Lemma Ylbp terminal m d:120*m<=d ->low_price m(Ylbc terminal+Ylbd*d)<=Ylbn terminal+Ylbo*d.
Proof.
intro H.
assert(U:YF account_loop+Qdpq.row_fee<=(Ylbo-Ylbd)*120)by(vm_compute;discriminate).
assert(V:Ylbd<=Ylbo)by(vm_compute;discriminate).
unfold Ylbn,Qdpt.low_price.
revert U V;generalize(YF account_loop+Qdpq.row_fee)Ylbo Ylbd(Ylbc terminal);intros r y z f U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Local Opaque Qdpt.low_price Ylbn Ylbo Ylbc Ylbd Y4n YlZy YlY2.
Section Systems.
Context(C low extra terminal flat:N)(short:N ->N).
Hypothesis Least:least_rate<=C.
Hypothesis Rates:low+extra<=C.
Hypothesis Flat_top:flat<=Y4n.
Hypothesis Short_top:forall L,short L<=19*L+300000.
Hypothesis Any_round:covered_starts(fun _ _ s0 k=>YbF low QG.entry_call(set_clock k s0)Yh0 terminal).
Hypothesis Flat_round:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z ->settled YbH z low extra Yh0 flat).
Hypothesis Short_round:forall L,covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z -> (forall q y,List.In q YAX ->reached YbH z q y ->Qdof.YlY9 L y) ->settled YbH z low extra Yh0(short L)).
Theorem Ylbq:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YjU z ->room sys<=room z+d) ->(forall z,reached sys_body sys YbH z ->room sys<=room z+d) ->YbF C sys_body sys(Yh guestFn_update_builder_from_tx)(Ylbn terminal+Ylbo*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ Qdoj.joint_system_tables(Yae _ _ Qdq3.Ylbm(Yae _ _ Any_round(Yae _ _ Flat_round(Yae _ _(Qdpv.YlbX YcE YeR)(Yla3 _ Short_round)))))))).
intros input ctxt s0 k(Facts&Tables&Pairs&Rate&Normal&Known&ShortRow)sys Root d Acc Bound s At Ms Hs.
change(reached sys_body sys YjU s)in At;change(Yeh C s YjU(Ylbn terminal+Ylbo*d)).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(proj2(Tables sys Root))as Outer;destruct(Pairs sys Root)as(Accounts&Pair).
destruct(QdoV.system_builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs&Enter).
destruct(Accounts inc b Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yl b))in Took;rewrite<-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yao(Yl b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yao(Yl b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Y0K C s _ _ _(Qdpt.low_counted C s(Ylbc terminal+Ylbd*d)tx acc m Least Ms Hs(Known sys s Root At)Ts Slot Cell _)(Ylbp terminal(w2n m)d ltac:(lia))).
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
pose proof(reached_trans _ _ _ _ _ _ Root Az)as Rs.
destruct(QdoV.YlXq b s z(proj1 Ms)Fs Enter Rz)as(fh&Visit&Entry&Loop&Tail).
assert(Cb:charged b 0).
{ destruct(proj1(Tables sys Root)inc b Seen Build Fb)as(_&tx2&acc2&c2&T2&S2&C2&_&Ch);destruct Ch as(tx3&acc3&c3&T3&S3&C3&_).
exists tx3,acc3,c3;split;[exact T3|split;[exact S3|split;[exact C3|apply N.le_0_l]]]. }
pose proof(Pair inc b fh z Seen Build Fb Visit Entry Loop Tail Az)as Two.
pose proof(Outer inc b fh z 0 Seen Build Fb Visit Entry Loop Tail Az Cb)as Lists.
assert(Low:low<=C)by(clear -Rates;lia).
assert(Term:YbF C YbH z Yh0 terminal).
{ intros x Rx Mx Hx;refine(YNC low C x _ _ Low scan_floor Mx Hx _).
exact(YiE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx). }
refine(Ylbe sys z C d terminal flat short Flat_top Short_top Mz Hz Two Lists(Bound z Az)Term _ _).
- intros x r y w Rx Mx Hx E Nm W;exact(YlXN _ _ _ _ low extra C scan_floor Rates(Normal sys z Root Az)x r y w Rx Mx Hx E Nm W).
- intros L Ready x r y w Rx Mx Hx E Nm W;exact(YlXN _ _ _ _ low extra C scan_floor Rates(ShortRow L sys z Root Az Ready)x r y w Rx Mx Hx E Nm W).
Qed.
End Systems.
End Qdq4.
Module Qdq5.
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
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QyA QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QyA QBR QfM Qddu Qddw.
Import ListNotations.
Open Scope hol_string_scope.
Definition limb_set:=(strlit "htab_set",QdVM.YL2)::QzC.Yke7.
Lemma limb_set_ok:Y2Z limb_set.
Proof.
refine(YRa _ _ _ _ _ _ QzC.Yke8 QdXd.set_declared _).
unfold Yjq,covered_starts;intros;apply YdP,QdVM.YVW.
Qed.
  Definition ws_prices:=paid_table(over limb_set)funded_prices QzC.Yke9.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu ws_layers)).
Proof.
refine(Ybn _ _ _(Yae _ _ limb_set_ok funded_environment)).
intros input ctxt s0 k(E&R).
exact(YkVO witness_rate _ _ _ QzC.Yke9 E _ _ R ws_checked).
Qed.
End Qdq5.
Module Qdq6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qap QaA.
Import string.
Import mlstring.
Import Ast.
Import Qap QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import Qap QaA QbQ FrameIterationWork QJ QbY.
Import QaN QmH QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qki QcL Qwz.
Open Scope N_scope.
Import QbY QdKm QiW QHh QDX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdq5 Qddu Qka QGR QkB.
  Definition leaf_given:=[(strlit "trie_lookup",QNz.trie_lookup_price);(strlit "ws_account_leaf",QdUA.leaf_fee)].
Definition leaf_chain:=List.map strlit["ws_get_account_optional";"ws_storage_root_of"].
Definition leaf_rows:=List.fold_left(YkeL leaf_given)leaf_chain(YFW leaf_given).
Definition rest_quote:=QfM.paid_quote(YaN leaf_rows)ws_layers read_rest.
Lemma leaf_holds {F} root(start:state 64 F):List.Forall(Ya9 root start)leaf_given.
Proof.
assert(T:List.Forall(Ya9 root start)QdUA.trie_given).
{ constructor;[refine(Yeq _ _ "trie_lookup" _ _ _(YdP _ _ _ _(QNz.trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
constructor;[exact(List.Forall_inv T)|constructor;[|constructor]].
intros ps p sh D.
exact(Y6D root start QdUA.trie_given(YFW QdUA.trie_given)(strlit "ws_account_leaf") (YPo root start QdUA.trie_given T)_ ps p sh QdUA.leaf_fee D QdUA.leaf_checked).
Qed.
Lemma leaf_env {F} root(start:state 64 F):Yik root start(YaN leaf_rows).
Proof.
pose proof(leaf_holds root start)as G.
exact(Y6D root start leaf_given _ _(Y6D root start leaf_given _ _(YPo root start leaf_given G))).
Qed.
Definition read_flat:=(Yx3 leaf_rows(Yh guestFn_ws_storage_root_of),YaN YrE(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YF read_rest+(n+100))(m-56*C)in Some(YF YYG+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yx3 YrE)(YaN YrE)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yx3 YrE)(YaN YrE)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yx3 YrE)(YaN YrE)(full_rate C)no_mark 60 Yh0.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE leaf_rows.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:QfM.Ycu witness_rate root start(QfM.Ybu ws_layers).
Hypothesis Dec:Ya9 root start YSn.
Lemma entry_env:Yik root start(YaN YrE).
Proof. exact(Ykgl root start[YSn](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->YbF C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->YbF C root start YYG n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(QdWm.read_paid root start C a m r _(Y8g root start leaf_rows(leaf_env root start)_ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QsF.YhvZ Q2).
intros s R M H;refine(YNC witness_rate C s read_rest r Rc _ M H _);[vm_compute;reflexivity|].
exact(QfM.paid_quote_ok _ _ _ _ _ _ _(leaf_env root start)Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:YTF f p ->YbF C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->YbF C root start body n.
Proof. intros D P ps body rt L;unfold YTF in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:YTF "ws_get_storage"YYG. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:YTF "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:YTF "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->YbF C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yx3 YrE)(YaN YrE)rate no_mark 60 p=Some n ->YbF C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yx3 YrE)(YaN YrE)rate no_mark root start(Y8g root start YrE entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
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
Theorem entry_rate_ok n:entry_rate C=Some n ->YbF C root start Yh0 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
End Qdq6.
Module Qdq7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import QaA FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN QcO Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QiW QDX.
Import Qrb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qka Qdq6 Qdq5 Qddu.
Definition economical_price:N:=Eval vm_compute in match entry_rate witness_rate with Some n=>n|None=>0 end.
Print economical_price.
Lemma storage_row_checked:match entry_rate witness_rate with Some n=>n=?economical_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Theorem economical_rate:covered_starts(fun _ _ s0 k=>YbF witness_rate QG.entry_call(set_clock k s0)Yh0 economical_price).
Proof.
refine(Ybn _ _ _(Yae _ _ decoder_capped ws_environment));intros input ctxt s0 k(D&Env).
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)witness_rate(N.le_refl _)Env _ _ Q).
intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qdq7.
Module Qdq8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ.
Import QcL ProtectedGlobal QdVP IRPreSettled QdaC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition removal:=Yh guestFn_remove_storage_write.
Local Abbreviation heap_key:=(strlit "heap_ptr").
Lemma removal_keeps:globals_check heap_key(routine_keeps_global heap_key 8)removal=true.
Proof. vm_compute;reflexivity. Qed.
Lemma remove_at_rate {F} root(start:state 64 F) (a b n:N): (forall s,reached root start removal s ->calm s removal n) ->settled root start a b removal n.
Proof.
intros Calm s t r k At M H E S W.
destruct(@QdaC.same F s t(globals_check_sound heap_key _(YvL heap_key 8)removal removal_keeps s t r(proj1 M)E))as[Eq Ht].
split;[|exact(Ht H)].
pose proof(Calm s At M H t r k E S ltac:(rewrite Eq;apply N.le_refl)W)as L.
rewrite Eq;apply N.add_le_mono_r;exact L.
Qed.
End Qdq8.
Module Qdq9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QaA.
Import string.
Import mlstring.
Import Ast.
Import QaA QT.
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
Import QN QT.
Open Scope N_scope.
Import QaA QbQ FrameIterationWork QJ QbY.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr.
Import list.
Import finite_map.
Import SourceSemantics.
Import QcL Qwz.
Open Scope N_scope.
Import QbY QdKm QiW QHh QDX.
Open Scope N_scope.
Import Qka Qdq6 Qdq5 Qddu.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Local Opaque evaluate Yi guestAst source_work.
  Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YNO trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(Yx3 YrE)(YaN YrE)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaN YrE f end.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed Yh0.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:Ya9 root start YSn.
Hypothesis Env:QfM.Ycu witness_rate root start(QfM.Ybu ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->YbF witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YNO _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Ys1 _ _ _ _ _ Fl),YdP;intros s r t k M E Nt W;destruct(Ykgg F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YkgY F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->YbF witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->YbF witness_rate root start p m)by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as<-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(Ys1 _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
End Row.
Eval vm_compute in List.map row_quote QdZw.YAX.
End Qdq9.
Module QdqA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qc6 Qka.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ QbQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr Qc6 QcL Qwz QbY QDX.
Import Qka QzC.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP IRPreSettled.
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
Import QT QN QJ QbX QQ Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ QQ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QQ QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QQ QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QQ QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QzC.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdq5 Qdq6 Qka Qkr.
  Definition rest_quote:=QfM.paid_quote(YaN Qdha.rest_map)ws_layers read_rest.
Definition rest_fee:N:=Eval vm_compute in match rest_quote with Some m=>m|None=>0 end.
Lemma rest_checked:rest_quote=Some rest_fee. Proof. vm_cast_no_check(eq_refl(Some rest_fee)). Qed.
Lemma settled_gap {F} root(start:state 64 F)C1 C2 E q n b d:settled root start C1 C2 q n ->n<=E*d -> (forall s t r,reached root start q s ->mapped s ->has_heap s ->evaluate(q,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s) -> (forall s,reached root start q s ->calm s q b) ->settled root start C1(C2+E)q b.
Proof.
intros P Le Gap Q s t r k Re M H Ev S W;destruct(P s t r k Re M H Ev S W)as(X&Ht);split;[|exact Ht].
destruct(Gap s t r Re M H Ev S)as[Eq|Lt].
- pose proof(Q s Re M H t r k Ev S ltac:(lia)W);rewrite Eq;lia.
- assert(Y:E*(room t+d)<=E*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in Y;rewrite !N.mul_add_distr_r in*;lia.
Qed.
End QdqA.
Module QdqB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat Qax QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qbt QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbQ Qbu QbY.
Import extra.
Import list.
Import Qmg QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qbw Qax Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import Qbu Qap QT.
Import option.
Import QN QT.
Import Qap QbQ Qbu FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr QcL Qwz QbY QdKm QDX.
Import Qka QdWn QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL Qbw QDX QEu.
Import List.
Import QbQ.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat Qax QHG QaN QT QN QJ Qbt Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qbt QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT Qap QN QbQ Qbu QbY.
Import list.
Import Qmg QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qbw Qax Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QGR QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qddu Qdq6 Qdq9 Qka Qkr.
Import QdoH QdqA QdVX Qzv.
  Definition read_extra:N:=350000000000.
Definition kept_part:N:=Eval vm_compute in(witness_rate+read_extra)*120-Qdha.made_fee.
Definition behind:N:=Eval vm_compute in N.max(200+Qdha.self_fee)(rest_fee+101-kept_part).
Definition world_fee:N:=Eval vm_compute in 800+Qdha.leaf_fee+behind.
Print rest_fee. Print kept_part. Print behind. Print world_fee.
Definition world_only(f:mlstring):option N:=if bool_decide(f=strlit "ws_get_storage")then Some world_fee else None.
Definition pre:=Yh guestFn_get_pre_tx_storage.
Definition pre_rows(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVM.YL2 else row_rows f.
Definition pre_quote:=cquote read_extra row_quote[strlit "record_pre_state_read"]pre_rows world_only 60 pre.
Definition pre_price:=Eval vm_compute in match pre_quote with Some v=>v|None=>0 end.
Print pre_price.
Import QEu QarA Qax.
Definition rec_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVM.YL2 else None.
Definition rec_quote:=squote 0 stride_quote[]rec_row 60(Ydzx true).
Definition fields_price:=Eval vm_compute in match rec_quote with Some v=>v|None=>0 end.
Print fields_price.
Lemma pre_ok:pre_quote=Some pre_price. Proof. vm_cast_no_check(eq_refl(Some pre_price)). Qed.
Lemma rec_ok:rec_quote=Some fields_price. Proof. vm_cast_no_check(eq_refl(Some fields_price)). Qed.
Definition rec_price:=Eval vm_compute in YF(YhT true)+(84+fields_price).
Print rec_price.
Local Opaque stride_quote squote.
Lemma rec_flat {F} root(start:state 64 F):settled root start 0 0(YhT true)rec_price.
Proof.
change rec_price with(YF(YhT true)+(84+fields_price)).
unfold YhT.
refine(Yl6q root start 0 0 _ _ _ _ _ 84 fields_price _ _).
{ intros s body ls rt z v j Re M H En B W;pose proof En as(vs&Args&L&_);rewrite(proj1 M)in L.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(w0& -> &Lw).
pose proof(YxX s "alloc" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split.
- rewrite !N.add_0_r.
assert(A:@Yb9 F YF(Yh guestFn_alloc)84).
{ refine(YamU _ _ _ _ _ Yex _);vm_compute;reflexivity. }
exact(A(set_locals ls(dec_clock s))_ _ _ M B ltac:(discriminate)W).
- exact(proj2(Y87(set_locals ls(dec_clock s))z w0 v M H(proj1 Lw)B)). }
refine(Yl6v root start 0 0 stride_quote[] (YlXg root start)rec_row _ 60(Ydzx true)fields_price rec_ok).
intros f ps body rt n Lookup Fl R.
unfold rec_row in R;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;injection R as<-.
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite Lookup in J;injection J as ->.
exact(Ys1 0 _ _ _ _ Fl(YdP _ _ _ _(QdVM.YVW F))).
Qed.
Lemma premises_fit:(Qdha.made_fee<=(witness_rate+read_extra)*56/\Qdha.made_fee+kept_part<=(witness_rate+read_extra)*120) /\101<=kept_part/\rest_fee+101<=behind+kept_part/\200+Qdha.self_fee<=behind/\800+Qdha.leaf_fee+behind=world_fee.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote rest_quote read_rest.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->YbF witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Hypothesis Rest:YbF witness_rate root start read_rest rest_fee.
Lemma world_settled:settled root start witness_rate read_extra YYG world_fee.
Proof.
apply Qdha.alive_settled;intros s Re M H;destruct premises_fit as(A1&A2&A3&A4&A5);rewrite<-A5.
refine(Qdha.read_alive(witness_rate+read_extra)root start rest_fee kept_part behind A1 A2 A3 A4 _ s Re M H).
intros u Ru Mu Hu;refine(YNC witness_rate(witness_rate+read_extra)u read_rest rest_fee _ _ Mu Hu(Rest u Ru Mu Hu));[vm_compute;discriminate|vm_compute;reflexivity].
Qed.
Lemma pre_low:settled root start witness_rate read_extra pre pre_price.
Proof.
refine(Yl77 root start witness_rate read_extra row_quote[strlit "record_pre_state_read"]Quote pre_rows _ world_only _ 60 _ _ pre_ok).
{ intros f ps body rt n D Fl;unfold pre_rows.
destruct(bool_decide(f=strlit "htab_set"))eqn:B;[apply bool_decide_spec in B;subst f|exact(Rows _ _ _ _ _ D Fl)].
intros[= <-];apply Ys1;[exact Fl|].
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite D in J;injection J as ->;exact(YdP _ _ _ _(QdVM.YVW F)). }
intros f ps body rt n L Sp;unfold world_only in Sp;destruct(bool_decide _)eqn:E;[|discriminate Sp];apply bool_decide_spec in E;subst f;injection Sp as<-.
assert(D:coded(strlit "ws_get_storage")=Some YYG)by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D;injection D as ->;exact world_settled.
Qed.
End Index.
End QdqB.
Module QdqC.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import Qap QT.
Import option.
Import QN QT.
Import Qap FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr QcL Qwz QbY QDX.
Import Qka QdWn QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qap Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT Qap QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdaC Qddu Qdq6 Qdq9 Qka Qkr.
Import QdoH QdqA QdVX QKI QdqB QdoJ.
Local Opaque row_quote stride_quote cquote squote Yi.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->YbF witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->YbF witness_rate root start body n.
Hypothesis Rest:YbF witness_rate root start read_rest rest_fee.
Lemma bind_cost:settled root start witness_rate read_extra(Yrd true) (YF(Yrd true)).
Proof.
unfold Yrd.
refine(YlXh _ _ _ _ _ _ _ _ _ pre_price rec_price 32 _ _ _ _).
- apply Yl6o;intros ps body rt D.
assert(C:coded(Ye4o true)=Some pre)by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ D)in C;injection C as ->.
exact(pre_low root start Quote Rows Rest).
- exact(rec_flat root start).
- change 32 with(w2n(n2w 32:word 64)+0);apply Yl7V;vm_compute;reflexivity.
- vm_compute;discriminate.
Qed.
Definition small_piece p:=squote read_extra row_quote[]row_rows 10 p.
Definition amount p:=match small_piece p with Some m=>m|None=>0 end.
Lemma piece p:small_piece p=Some(amount p) ->settled root start witness_rate read_extra p(amount p).
Proof. intro H;unfold small_piece in H;exact(Yl6v root start witness_rate read_extra row_quote[]Quote row_rows Rows 10 _ _ H). Qed.
Lemma raise_price C D p a b:settled root start C D p a ->a<=b ->settled root start C D p b.
Proof. intros P L u v r k R M H E S W;destruct(P u v r k R M H E S W);split;[lia|assumption]. Qed.
Lemma low_index:settled root start witness_rate read_extra(Yh guestFn_idx_start_storage)1600000000000.
Proof.
eapply raise_price.
- apply Yl6l.
do 3(eapply Yl6m;[apply piece;vm_compute;reflexivity|]).
eapply Yl6q.
+apply Yl6o;intros ps body rt D.
assert(C:coded(strlit "htab_get")=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ D)in C;injection C as ->.
apply piece;vm_compute;reflexivity.
+eapply Yl6m;[apply piece;vm_compute;reflexivity|exact bind_cost].
- vm_compute;discriminate.
Qed.
Theorem index_at_rate b:(forall s,reached root start(Yh guestFn_idx_start_storage)s ->calm s(Yh guestFn_idx_start_storage)b) ->settled root start witness_rate 400000000000(Yh guestFn_idx_start_storage)b.
Proof.
intro Calm;refine(settled_gap root start witness_rate read_extra 50000000000 _ _ b 32 low_index _ _ Calm).
- vm_compute;discriminate.
- intros s t r _ M H E S;exact(YlF2 s t r M H E S).
Qed.
End Index.
End QdqC.
Module QdqD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdTe.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qgr QcL Qwz QbY QDX.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdo9 QdoB QdoC QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QXZ QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdoD QdoE Qjc Qkr.
Import QdVY QdoH QdoG QdVP.
Import ProtectedGlobal.
Definition setter_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVM.YL2 else None.
Definition staged p:=squote 250000000000 stride_quote[strlit "bal_ensure_account"]setter_row 60 p.
Definition insertion:=Yh guestFn_add_storage_write.
Definition total:=Eval vm_compute in match staged insertion with Some m=>m|None=>0 end.
Lemma staged_ok:staged insertion=Some total.
Proof. vm_compute;reflexivity. Qed.
Local Opaque stride_quote squote insertion.
Lemma insertion_settled {F} root(start:state 64 F):settled root start 0 250000000000 insertion total.
Proof.
pose proof staged_ok as Price;unfold staged in Price.
refine(Yl6v root start 0 250000000000 stride_quote[strlit "bal_ensure_account"] (YlXg root start)setter_row _ 60 insertion total Price).
intros f ps body rt n Lookup Fl R.
unfold setter_row in R;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;injection R as<-.
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite Lookup in J;injection J as ->.
exact(Ys1 0 _ _ _ _ Fl(YdP _ _ _ _(QdVM.YVW F))).
Qed.
Lemma total_limit:total<=1590000000000*8.
Proof. vm_compute;discriminate. Qed.
  Lemma add_at_rate {F} root(start:state 64 F) (a b n:N):1840000000000<=a+b -> (forall s,reached root start insertion s ->Yzy(globals s)) -> (forall s,reached root start insertion s ->calm s insertion n) ->settled root start a b insertion n.
Proof.
intros Le Al Calm.
assert(K:total<=(a+b-250000000000)*8)by(pose proof total_limit;lia).
pose proof(settled_gap root start 0 250000000000 _ insertion total n 8(insertion_settled root start)K(fun s t r Re M H E S=>YlXb s t r M H(Al s Re)E S)Calm)as P.
unfold settled in*;replace(a+b)with(0+(250000000000+(a+b-250000000000)))by lia;exact P.
Qed.
End QdqD.
Module QdqE.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr QjT Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdTe Qc6 Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qrb Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qac Qc4 QY QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import Qac QbX QiG Qat QHG QaN QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe7 QiW QfA QcN QcO Qgr QjT Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdPr.
Import QcN QcO Qgr QjT IRBackCapBuilderShift Qdq Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcO QcN Qdq QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdq5 Qddu Qdq6 Qdq9 QdoE.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7X else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7X) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=400000000000.
Lemma rest_paid {F} root(start:state 64 F):QfM.Ycu witness_rate root start(QfM.Ybu ws_layers) ->YbF witness_rate root start Qka.read_rest QdqA.rest_fee.
Proof. intro Env;exact(QfM.paid_quote_ok _ _ _ _ _ _ _(Qdha.rest_env root start)Env QdqA.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yh0 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Theorem system_build_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z ->settled YbH z witness_rate lean_extra Yh0 lean_price).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ YlF1(Yae _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya9 QG.entry_call(set_clock k s0)YSn).
{ intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl77 YbH z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yh0 _ Q).
- intros p n Qp;exact(YiE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YiE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n L Fl Qf=>YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf))as InnerRows.
pose proof(YiE _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YAX)by(left;reflexivity).
refine(QdqC.index_at_rate YbH z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YAX)by(right;left;reflexivity).
refine(QdqD.add_at_rate YbH z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>YlXc y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YAX)by(right;right;left;reflexivity).
refine(Qdq8.remove_at_rate YbH z witness_rate lean_extra _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.
Print lean_price.
Print lean_price.
End QdqE.
Module QdqF.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdTe Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB Qgr QcL Qwz QbY QdKm QiW QDX.
Import Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import QbQ.
Import Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qc4.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QJ Qe7 QiW QfA Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL QdPp QdPr.
Import Qgr IRBackCapBuilderShift Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdq5 Qddu Qdq6 Qdq9.
Import Qdoe Qdof Qdok.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl7X else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Yl7X) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=400000000000.
Lemma rest_paid {F} root(start:state 64 F):QfM.Ycu witness_rate root start(QfM.Ybu ws_layers) ->YbF witness_rate root start Qka.read_rest QdqA.rest_fee.
Proof. intro Env;exact(QfM.paid_quote_ok _ _ _ _ _ _ _(Qdha.rest_env root start)Env QdqA.rest_checked). Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yh0 with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yh0 with Some n=>n=?base_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yh0=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+300000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,Qdod.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVS.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra row_quote row_open row_rows Yh0 base_price.
Lemma lean_checked L:exists n,cquote lean_extra row_quote row_open row_rows(quick_call L)60 Yh0=Some n/\n<=lean_price L.
Proof.
exact(YlYK lean_extra row_quote row_open row_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yh0 base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End QdqF.
Module QdqG.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr QjT Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QiW QdPn QdPr QdPp QdZw Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdTe Qc6 Qka.
Import IRPreSettled Qda2.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import QbQ FrameIterationWork QY QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qrb Qka QdWn QzC QyV.
Import IRPreSettled QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVV QdVY Qdo0 QdVP Qda2 IRPreSettled.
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
Import QT QN QJ QbX Qac Qc4 QY QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import Qac QbX QiG Qat QHG QaN QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QY QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO Qac QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QGd QuX Qm9 QY QXZ QOy QMq QfD QAM QrH QOk QPq QI2 QIC Qd0e Q6e QET QiW QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qh6 Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qe7 QiW QfA QcN QcO Qgr QjT Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbQ QbY.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPp QdPr.
Import QcN QcO Qgr QjT IRBackCapBuilderShift Qdq Qka.
Import Qab QdPt QdQ4 QdPs QdPu Qka QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcO QcN Qdq QdQ5 QdTg QdPp QzC QyV.
Import QdXG Qda2 IRPreSettled.
Import QdTh Qda8 QdVP Qda9 QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdq5 Qddu Qdq6 Qdq9 QdoE.
Import Qdoe Qdof.
Import QdqF.
Local Opaque row_quote leaf_rows Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Local Opaque quick_call lean_price add_fee remove_body_fee.
Theorem system_build_row L:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbH z -> (forall q y,List.In q YAX ->reached YbH z q y ->YlY9 L y) ->settled YbH z witness_rate lean_extra Yh0(lean_price L)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ YlF1(Yae _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At Compact.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya9 QG.entry_call(set_clock k s0)YSn).
{ intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
destruct(lean_checked L)as(price&Q&Small).
refine(Qdov.YlZ6 YbH z witness_rate lean_extra Yh0 price(lean_price L)_ Small).
refine(Yl77 YbH z witness_rate lean_extra row_quote row_open _ row_rows _(quick_call L)_ 60 Yh0 _ Q).
- intros p n Qp;exact(YiE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n Lk Fl Qf;exact(YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf)).
- pose proof(fun p n Qp=>YiE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(fun f ps body rt n Lk Fl Qf=>YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n Lk Fl Qf))as InnerRows.
pose proof(YiE _ _ _ _ _ _ _ Rz(rest_paid QG.entry_call(set_clock k s0)Env))as InnerRest.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n Lk Sp;destruct(quick_cases L f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YAX)by(left;reflexivity).
refine(QdqC.index_at_rate YbH z Inner InnerRows InnerRest _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YAX)by(right;left;reflexivity).
refine(QdqD.add_at_rate YbH z witness_rate lean_extra _ ltac:(vm_compute;discriminate) (fun y Ry=>YlXc y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(Qdof.add_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YAX)by(right;right;left;reflexivity).
refine(Qdq8.remove_at_rate YbH z witness_rate lean_extra _ _);intros y Ry;exact(Qdof.remove_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
Qed.
End QdqG.
Module QdqH.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN Qgr Qzn Qxd Q0x Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e QdPN QZ4 QdPn QdPr QdPp Qda1.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbY.
Import extra.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL QdPp QdTe Qc6.
Import QdWo IRPreSettled.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaN QdW Qfc Qii Qf5 QnI QdJL QcN Qgr Qc6 QcL Qwz QbY QDX.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX.
Import List.
Import Qda4 QdVX Qdnr Qdnt Qdnu QdVP IRPreSettled.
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
Import QT QN QJ QbX Qc4 QG.
Import alignment.
Import QVQ QaR QaX Q5u QaN.
Import words alignment.
Import SourceSemantics.
Import QbX QiG Qat QHG QaN QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qab Qao Qfp.
Import finite_map alist.
Import QT QqC QJ QN Qau QG.
Import HostMemory.
Import Qa7 QaP Qab Qw9 QiG QzE QaN QbO QJ QN QG Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e Q6e QET QfA QZ4 QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QcU Qxd Q0x QdJ0 QdJ3 QdJ4 QdJ5.
Import Basic Ast HostMemory.
Import QN QT QG QJ Qe7 QfA QcN Qgr Qwh Qzn Qxd Q0x QdJ6.
Import panSem.
Import panProps.
Import QT QN QbY QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL QdPp QdPr.
Import QcN Qgr IRBackCapBuilderShift.
Import Qab QdPt QdQ4 QdPs QdPu QdJ7 QdJ6 QdJ4 QdJ3 QdJ0 QdJ5 Qxd QcN QdQ5 QdTg QdPp QdWo.
Import QdXG IRPreSettled.
Import QdTh Qda8 QdVP QdaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdq4.
  Definition Ylbr:N:=Eval vm_compute in Ylbn Qdq7.economical_price.
Print Ylbr.
Theorem Ylbs rate:2000000000000<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YjU z ->room sys<=room z+d) ->(forall z,reached sys_body sys YbH z ->room sys<=room z+d) ->YbF rate sys_body sys(Yh guestFn_update_builder_from_tx)(Ylbr+Ylbo*d)).
Proof.
intro Le;change Ylbr with(Ylbn Qdq7.economical_price).
refine(Ylbq rate 1600000000000 400000000000 Qdq7.economical_price QdqE.lean_price QdqF.lean_price _ Le _ QdqF.lean_price_small Qdq7.economical_rate QdqE.system_build_row QdqG.system_build_row).
- eapply N.le_trans;[|exact Le];vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
End QdqH.
Module QdqI.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qak Qe7 QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI QX9 Q0x.
Open Scope N_scope.
Import QaA Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE QZ QaN QbO Qac QJ QN QG Qak Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QY QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QX9 Q6e QdL8 QdPI QdPN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y7X.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdWx QdWw QdTe QdTf QdPO Qc6 QZ QfA.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yag sys YbH z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yj z tx 32=panSem.Word tab/\Yj s tx 32=panSem.Word tab/\ Yj s tab 24=Yj z tab 24.
Import QdWy QdWz Q0M Qac.
Import words.
Import QdXk QdXg QdXl.
  Definition merge_base:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Definition merge_byte:N:=Eval vm_compute in(merge_step+union_allowance inner_limit)/120+1.
Lemma merge_affine m d:120*m<=d ->priced_merge(union_allowance inner_limit)m<=merge_base+merge_byte*d.
Proof.
intros D.
assert(Unit:merge_step+union_allowance inner_limit<=merge_byte*120)by(vm_compute;discriminate).
change merge_base with(priced_merge(union_allowance inner_limit)0);unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite<-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem transaction_merge_delta:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys merge_program s ->forall d,(forall z,reached Yag(YdX 1 sys)YbH z ->room sys<=room z+d) ->Qb5.Ybr s merge_program(merge_base+merge_byte*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(YlAv YcE YeR) (Ymk 1 _(transaction_delta YcE YeR))))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &z&tab&Rz&Tz&Oz&Os&Same).
destruct(Delta(YdX 1 sys)z(Yju 1 _ _ _ _ Root)Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &Budget).
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+120*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof((merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(YlAt _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply merge_affine;lia.
Qed.
End Facts.
End QdqI.
Module QdqJ.
Import Qtf Qlr Qda QZ Qar.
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
Import QCx.
Import QE3.
Import QkZ.
Import QXf.
Import Q9d.
Import Qda.
Import Qa7.
Import QuS QIg QaQ QaC QcC Qb7 QbW Qew Qat QfA QT QU QbS Qan QJv QAg Qa9 QcR Qai QJ Qb0 Qab Qqx QeG QrH QA8 QGZ Qu0 QBi QCv Qo5 Qk3 QN Qar QG Qay QAj QfD Quu QcA QbT Qae QdS Qd2 Qag Qaf QY Qah QQ QZ QaT QDo QeF QuX Qdr QVX Qci0 Qtf QN3 Q9x Qlr QwS Qau Qac QnX Qcne QUD QTu QgI QL9 Qlz Qmi.
Import Q9d.
Import Qda Qa7.
Import QuS QIg QaQ QaC QcC Qb7 QbW Qew Qat QfA QT QU QbS Qan QJv QgI QAg Qa9 QcR Qai QJ Qb0 Qab Qqx QeG QrH QA8 QGZ Qu0 QBi QCv Qo5 Qk3 QN Qar Qau QG Qay QAj QfD Quu QcA QbT Qae QdS Qd2 QVX Qag Qaf QY Qah QQ QZ QwS Qlr QaT QDo QeF QN3 QuX Qba QT2 Qtf.
Import Qtf Qlr Qda QZ Qar.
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
Import QCx.
Import QE3.
Import QkZ.
Import QXf.
Import Q9d.
Import Qda.
Import Qa7.
Import QuS QIg QaQ QaC QcC Qb7 QbW Qew Qat QfA QT QU QbS Qan QJv QAg Qa9 QcR Qai QJ Qb0 Qab Qqx QeG QrH QA8 QGZ Qu0 QBi QCv Qo5 Qk3 QN Qar QG Qay QAj QfD Quu QcA QbT Qae QdS Qd2 Qag Qaf QY Qah QQ QZ QaT QDo QeF QuX Qdr QVX Qci0 Qtf QN3 Q9x Qlr QwS Qau Qac QnX Qcne QUD QTu QgI QL9 Qlz Qmi.
Import Q9d.
Import Qda Qa7.
Import QuS QIg QaQ QaC QcC Qb7 QbW Qew Qat QfA QT QU QbS Qan QJv QgI QAg Qa9 QcR Qai QJ Qb0 Qab Qqx QeG QrH QA8 QGZ Qu0 QBi QCv Qo5 Qk3 QN Qar Qau QG Qay QAj QfD Quu QcA QbT Qae QdS Qd2 QVX Qag Qaf QY Qah QQ QZ QwS Qlr QaT QDo QeF QN3 QuX Qba QT2 Qtf.
Import Q9d.
Import Qda Qa7.
Import QuS QIg QaQ QaC QcC Qb7 QbW Qew Qat QfA QT QU QbS Qan QJv QgI QAg Qa9 QcR Qai QJ Qb0 Qab Qqx QeG QrH QA8 QGZ Qu0 QBi QCv Qo5 Qk3 QN Qar Qau QG Qay QAj QfD Quu QcA QbT Qae QdS Qd2 QVX Qag Qaf QY Qah QQ QZ QwS Qlr QaT QDo QeF QN3 Qtf Qlz QL9 QUD Qcnl.
Import Q0r Qc5s QwS QcnT QcnV Qd0d Qcnp QdPK QdPL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YeH en ->reached Yba en Ybp b ->Yl b=Yl en ->evaluate(Ybp,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->YdQ start sys bs arr ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->Yoe tailfin en tx packet ->YpC(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->YoX tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) ->let Q:=Yol z0 h0 bs prior in Yh1 z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,Yxt bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->YtX z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycd Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\YdF en dir(YiK c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached Yba en Ybp b ->Yl b=Yl en ->evaluate(Ybp,b)=(None,final) ->YeZ b bs arr/\Yb6 b tx/\ YSC sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) -> (forall b q c len,Yl b=Yl en ->target_clear sys bs tx arr q ->YV q c len ->YZ b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) ->QdWw.YlAp b s tx/\exists extra H Old,YVV s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Yba en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YOD z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->YdF b dir(YiK c l)).
{ intros c l J;exact(YXL en b dir(YiK c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat ReadsB). }
destruct(YiyT input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words QClear ReadsAll(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece) (fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>YVE b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as(Finished0&_).
split.
{ clear -Fe Finished0.
destruct Finished0 as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yl s=Yl last)by exact(eq_trans Fe Eq).
exists mid,(Yq outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yj(Yl s)tx 32=panSem.Word(Yq outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yj(Yl s)(Yq outer)24=Yj mid(Yq outer)24);rewrite Fin.
exact(QdWw.YlAo mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
}
pose proof(YiyY b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yd3 z0 en b bs tx Frame(Ycg z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycd Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(Yksp start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbJ _ _ _ _ SysS)Dom0)(eq_trans(QT2.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))).
Qed.
End QdqJ.
Module QdqK.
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
Import QCx.
Import QE3.
Import QkZ.
Import QXf.
Import Q9d.
Import Qa7.
Import Qb7 Qat QfA QT QJv Qai QJ Qab QGZ QN QG QAj QfD QcA QbT QaT QDo Qdr Qci0 QN3 Q9x Qau Qmi.
Import Q9d.
Import Qa7.
Import Qb7 Qat QfA QT QJv Qai QJ Qab QGZ QN Qau QG QAj QfD QcA QbT QaT QDo QN3.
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
Import QCx.
Import QE3.
Import QkZ.
Import QXf.
Import Q9d.
Import Qa7.
Import Qb7 Qat QfA QT QJv Qai QJ Qab QGZ QN QG QAj QfD QcA QbT QaT QDo Qdr Qci0 QN3 Q9x Qau Qmi.
Import Q9d.
Import Qa7.
Import Qb7 Qat QfA QT QJv Qai QJ Qab QGZ QN Qau QG QAj QfD QcA QbT QaT QDo QN3.
Import Q9d.
Import Qa7.
Import Qb7 Qat QfA QT QJv Qai QJ Qab QGZ QN Qau QG QAj QfD QcA QbT QaT QDo QN3 Qcnl.
Import Q0r Qc5s Qaw Qd0d Qd0h Qcnp QdqJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas o ->reached Yas o body sys ->reached body sys YeH inc ->YjX5 start sys o inc inc packet bs pl rows n bo arr ->reached Yba inc Ybp b ->Yl b=Yl inc ->evaluate(Ybp,b)=(None,final) ->lower<=clock final ->reached Yba inc(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->exists tx,QdWw.YlAp b s tx/\exists extra H Old,YVV s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&z0&h0&previous&prior&oldOwn&oldTx&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41&F42&F43&F44&F45&F46&F47&F48&F49&F50&F51&F52&F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx D(Yab _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End QdqK.
Module QdqL.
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
Import QCx.
Import QXX.
Import Qns QE3.
Import QXE.
Import Qm9 QkZ QWD QVE QXq QLt QXf QYk Q6v.
Import QS1 Q2Q Q2P Qdr Qci0 Q9x QcnW Qac QnX Qcnh Q3J Qcj1 Qciz QTu Qcni QXg Q29 Qmi Q3w QuX Qsf Q9d.
Import QZa Qa7.
Import QuS QIg QaC QcC Qb7 QbW Qew Qat QfA QT QU QbS Qan QJv QgI QAg Qa9 QcR Qai QJ Qb0 Qab Qqx QeG QrH QA8 QGZ QRy Qu0 QBi QCv Qo5 Qk3 QN Qau QG Qay QAj QfD Quu QcA QbT Qae QdS Qd2 Q6M Qag Qaf QY Qah QQ Qbh QZ QaT Qbk QDo QeF QN3 Qtf Qlz QQy QVS QL9 QUD Qcnl Qcnm.
Import Qcnm Q0r Qcnq QcnS Qc5s QcnT QcnV Qd0c Q6e Qd0d Qcnp QdQ1 QdJ0 Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YeH en ->reached Yba en Ybp b ->Yl b=Yl en ->evaluate(Ybp,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->YdQ start sys bs arr ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->Yoe tailfin en tx packet ->YpC(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->YoX tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yaf true)=Some(ValWord(Yq ix)) ->YaC sys h ix ->w2n dir<=w2n(Yq ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Ygt pl bo a ->Yfd owns lo bs arr buf a) ->let Q:=fun(_:word 64)(_:N)=>False in Qc3g.YvV en bs -> (forall b final,reached Yba en Ybp b ->Yl b=Yl en ->evaluate(Ybp,b)=(None,final) ->YeZ b bs arr/\Yb6 b tx/\ YSC sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->QdWw.YlAp b s tx/\exists extra H Old,YVV s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys Yba en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya5 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbG b msg).
{ pose proof(YwI en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YB4 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnM b _ r p k R Piece);lia. }
pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:YdF b dir(YnN Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Yxo b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YiyT input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)ReadsAll(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end) (fun c l(J:Q c l)=>match J with end))as(Finished0&_).
split.
{ clear -Fe Finished0.
destruct Finished0 as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yl s=Yl last)by exact(eq_trans Fe Eq).
exists mid,(Yq outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yj(Yl s)tx 32=panSem.Word(Yq outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yj(Yl s)(Yq outer)24=Yj mid(Yq outer)24);rewrite Fin.
exact(QdWw.YlAo mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
}
pose proof(YiyY b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:Qc3g.YvV b bs)by exact(Qc3g.YhRI en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(YaU b bs)(block_rows++[YaJ])old/\forall r,List.In r old ->YaC b h0 r).
{ pose proof Input as(_&h0&_&_&_&old&fresh&_&_&_&BlO&_&_&StrongO&_).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0&old&RowsO&ReadyO).
exact(YkwF start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 old M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas o ->reached Yas o body sys ->reached body sys YeH inc ->YkPO start sys o inc packet bs pl rows n bo arr ->Qc3g.YvV inc bs ->reached Yba inc Ybp b ->Yl b=Yl inc ->evaluate(Ybp,b)=(None,final) ->lower<=clock final ->reached Yba inc(Yh guestFn_merge_tx_into_block)s ->Yl s=Yl final ->exists tx,QdWw.YlAp b s tx/\exists extra H Old,YVV s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v D(Yab _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer(fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End QdqL.
Module QdqM.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qe7 QaJ QbV QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI Q0x.
Open Scope N_scope.
Import Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp QcH Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qai Qa7 QaP QcA Qab Qw9 QiG QzE Qaf QaN QQ QbO QJ QN QG Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw Qah QuX Qm9 QY QXZ QOy QMq QaJ QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm Q6e Qcnp QdL8 QdPI QdPN.
Import QcU Qh6 Qai QbV QcA Qaf.
Import QOt.OpusSystemCutLater.
Import QdPO QdPw QdJ4 QdPy QdqK QdqL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y7X.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition Ylbt(sys s:S)tx:Prop:=exists b,reached sys_body sys Ybp b/\ QdWw.YlAp b s tx.
Theorem system_seeded_from input ctxt s0 k lower sys(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Yfx start(lower+1+1) ->reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->exists bs tx arr extra H Old,YVV s bs tx arr extra H Old/\ Ylbt sys s tx.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkwB sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&final&Seen&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yay _ _ _ _ Build)as T3.
assert(Rb:reached sys_body sys Ybp b).
{ destruct sys_seed_tail as(q&Eq&_);rewrite Eq in Seen.
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Seen(seq_left_run _ _ _))Build). }
assert(Late:lower+1+1<=clock inc)by lia.
destruct(YjZw input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(YkwE input ctxt s0 k lower inc D U P Seeds Late First)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts&Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx&Link&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;split;[exact Seed|exists b;auto].
- destruct(YkwD input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx&Link&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;split;[exact Seed|exists b;auto].
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->exists bs tx arr extra H Old,YVV s bs tx arr extra H Old/\ Ylbt(YdX 2 sys) (YdX 2 s)tx).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock(k+2)s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds:YbO(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(system_seeded_from input ctxt s0(k+2)0(YdX 2 sys) (YdX 2 s)D U1 P1 Seeds Txs(Yju 2 _ _ _ _ Root) (Yju 2 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed&Link).
exists bs,tx,arr,extra,H,Old;split;[|exact Link];exact(Yksw 2 s _ _ _ _ _ _ Seed).
Qed.
End Facts.
End QdqM.
Module QdqN.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qak Qe7 QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd QxI QX9 Q0x.
Open Scope N_scope.
Import QaA Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QzE Qaf QZ QaN QbO Qac QJ QN QG Qak Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QY QXZ QOy QMq QrH QOk QPq QI2 QIC Qd0e QET QfA QaT Qau QdCC Qwh QdIa QdIb QCH QdIl QdIm QX9 Q6e QdL8 QdPI QdPN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y7X.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdWx QdWw QdTe QdTf QdPO Qc6 QZ QfA.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yag sys YbH z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yj z tx 32=panSem.Word tab/\Yj s tx 32=panSem.Word tab/\ Yj s tab 24=Yj z tab 24.
Import QdWy QdWz Q0M Qac.
Import words.
Import QdXk QdXg QdXl QdqI.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem Ylbu:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->forall d,(forall z,reached sys_body(YdX 2 sys)YbH z ->room sys<=room z+d) ->Qb5.Ybr s merge_program(merge_base+merge_byte*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(QdqM.system_merge_seeded YcE YeR) (Ymk 2 _ Qdq3.Ylbm)))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &b&Rb&z&tab&Visit&Tz&Oz&Os&Same).
pose proof(reached_trans _ _ _ _ _ _ Rb Visit)as Rz.
pose proof(Yju 2 _ _ _ _ Root)as Raised.
assert(Code:code(YdX 2 sys)=Yi)by exact(YJ _ _(proj1 M)_ _ Root).
destruct(QdQ4.YkwH _ _ Code Rz)as(inc&b0&fh&endz&Seen&Build&Frame&Visit0&Entry&Loop&Tail& <-).
destruct(proj2(Delta(YdX 2 sys)Raised)inc b0 fh z Seen Build Frame Visit0 Entry Loop Tail Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &_&Budget&_).
change(Yj s tx 32=panSem.Word tab)in Os.
change(Yj s tab 24=Yj z tab 24)in Same.
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+128*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof((merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(YlAt _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s(union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site)U Outer r t j E Good W)_).
apply merge_affine;lia.
Qed.
End Facts.
End QdqN.
Module QdqO.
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
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG.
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
Import Qtm Qmi QzZ Qaw QOy QMq QSE Que.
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
Import QG QN QaN QcU QJ Qab Qaw Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QG QN QJ QaT Qau Qat Qab ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 Qgj QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcN QcO Qdq Qfe QcH Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QGY QcL QfM QdOq QdPH Qki QkB Qgr QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPU QcH.
  Import QdnS Qdnp QdXF QdPV QdPW QdJn QdQ5 QdWe Qxu QdXc QdXm.
  Import QT QN QJ QG Qkb QfA QZ4 Qab QdIa QdPr Qc6 QcL.
Import QfM QdWt QdpC QdpF Qdq4.
  Definition settle_rate:N:=2232000000000.
Definition system_list:list(mlstring*N):=((strlit "merge_tx_into_block",YlBZ)::Yrj).
Definition Ylbv:=row_price[] (YiL system_list)Qdnp.low_rows.
Definition Ylbw:=surcharge(Yla7 0 QdqI.merge_base)Ylbv(YiL system_list) (Ybu Qdnp.low_rows)YvC.
  Definition Ylbx:N:=Eval vm_compute in match Ylbw with Some n=>n|None=>0 end.
Lemma Ylby:YWM Ylbw Ylbx=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Print Ylbx.
Definition Ylbz base slope:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvC sys ->forall d,(forall z,reached YvC sys QZ4.YjU z ->room sys<=room z+d) ->(forall z,reached YvC sys YbH z ->room sys<=room z+d) ->YbF lean_rate YvC sys YcSq(base+slope*d)).
Section Shared.
Local Opaque YiL Yrj Qdnp.low_rows row_table row_price.
  Theorem Ylc0 base slope D:Yjq YCP YCf ->YHH ->YlBc ->Ylbz base slope ->lean_rate+(slope+QdqI.merge_byte)<=D ->YAy D YvC(Ylbx+base).
Proof.
intros G Bl M B Le.
refine(YlaC lean_rate D base slope QdqI.merge_byte QdqI.merge_base system_list Qdnp.low_rows Ylbv Ylbx _ B Le(some_value _ _ Ylby)).
refine(Ybn _ _ _(Yae _ _(Qdnp.low_lists G Bl) (Yae _ _ M(QdqN.Ylbu Qdq.YcE Qfe.YeR)))).
intros input ctxt s0 k((L&Rows) &Merge&Actual)x Rx.
assert(Gl:List.Forall(Ya9 YvC x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykti(Merge x Rx))|].
refine(List.Forall_impl _ _ L);intros a;exact(Yktm _ _ _ _ Rx a). }
pose proof(Rows x Rx)as Paid.
split;[exact Gl|split;[exact Paid|split]].
2:{ intros d Bound s r t j At _ E Good W;exact(Actual x s Rx At d Bound r t j E Good W). }
intros p m Q;exact(YksF lean_rate YvC x[] (YiL system_list)Qdnp.low_rows p m(Yz1 YvC x system_list Gl) (List.Forall_nil _)Paid Q).
Qed.
End Shared.
  Definition builder_base:N:=Eval vm_compute in QdqH.Ylbr.
Definition Ylc1:N:=Eval vm_compute in Ylbo.
Definition precise_builder:Prop:=Ylbz builder_base Ylc1.
Theorem precise_builder_ok:precise_builder.
Proof. refine(QdqH.Ylbs lean_rate _);vm_compute;discriminate. Qed.
Definition system_flat:N:=Eval vm_compute in Ylbx+builder_base.
Print system_flat.
Theorem system_paid:Yjq YCP YCf ->YHH ->YlBc ->precise_builder ->YAy settle_rate YvC system_flat.
Proof.
intros G Bl M B;change system_flat with(Ylbx+builder_base).
refine(Ylc0 builder_base Ylc1 settle_rate G Bl M B _);vm_compute;discriminate.
Qed.
Definition checked_small:N:=Eval vm_compute in Yktx(YkYn system_flat).
Definition tail_small:N:=Eval vm_compute in Yktx(YkYm checked_small).
Lemma small_computed:YWM(YkYn system_flat)checked_small=true/\YWM(YkYm checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdWe.receipt_extra+tail_small+settle_rate*251658241.
Lemma requests_price_is:200+QdWe.receipt_extra+tail_small+settle_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjq YCP YCf ->YHH ->YlBc ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small settle_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+settle_rate*251658241.
Lemma small_system_eq:system_flat+settle_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjq YCP YCf ->YHH ->YlBc ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUo _ _ _ _ _ Sys u r z j At Mu(Yktw _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ settle_rate(YlBI _ u M B U P At));lia.
Qed.
End QdqO.
Module QdqP.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcH Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qcj Qas QcL Qddu QcN QcO Qdq.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qddw QBd QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yeh C s mpt_in from_base).
Proof.
intro Big;refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:Y7 u).
{ refine(Yld mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QdqP.
Module QdqQ.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ Qf1 Qaf Qiz Qbu Qpo QQ Qap Qnz QmQ QbY QbQ Qbe Qlx QcO Qgr QdK8 Qyh QdKD QdKE QnC Qfc QoO.
Open Scope N_scope.
Import QyA.
Definition YNf:=walk_table|+ (strlit "memcpy",QdVI.copy).
Lemma Ylc2 F:@Ydp F(YaN YNf).
Proof.
intros f ps p sh n Decl Lookup.
unfold YNf,YaN in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|Z].
- subst f;injection Lookup as<-;exact(QdVI.Y0U F ps p sh Decl).
- exact(Ykb7 F _ _ _ _ _ Decl Lookup).
Qed.
Definition ref_price:N:=Eval vm_compute in match cell_body YNf(Yh guestFn_node_write_ref)with Some n=>n|None=>0 end.
Print ref_price.
Definition short_table:=YNf|+ (strlit "node_write_ref",ref_price).
Lemma Ylc3:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylc4:cell_body YNf(Yh guestFn_node_write_ref)=Some ref_price.
Proof. vm_compute;reflexivity. Qed.
Lemma short_table_sound F:@Ydp F(YaN short_table).
Proof.
exact(YlN _ _ _ _ _ _(Ylc2 F)Ylc3(Ykb1 F _ _ _(Ylc2 F)Ylc4)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))Yiw with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))Yiw=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque short_table sharp_rows.
Theorem walk_row_work F:@Yb9 F YF Yiw walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykb1 F _ _ _ _ B).
exact(YlN _ _ _ _ _ _(short_table_sound F)finish_decl(Ykb1 F _ _ _(short_table_sound F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbFg.
Theorem sharp_walk_work {F} root(start:state 64 F):YbFk root start ->Yb0 root start(While Yi4 Yiw)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yi4 Yiw)st/\mapped st/\ ((~Yb0L Yi4 st/\j=0) \/exists ptr chain,Yk4 st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbFh _ _ _ Layout);nia].
eapply(YnU YF Yi4 Yiw inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0L Yi4 st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbFh _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1E Yiw eq_refl F _ _ Body).
- assert(Next:reached root start(While Yi4 Yiw)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0L Yi4 u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFj;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbFg.
Theorem fill_covered:Yjq(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ybn _ _ _(Yae _ _ Ykb3 Ykb2));intros input ctxt s0 k(Env&Size).
refine(YVI _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QdqQ.
Module QdqR.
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
Import QU QT Qb5 Qap QQ QN QbP QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ QuM Qp5 Qbq Qjf Qe7 QCJ QmH QmU Qo8 Qb5.
Local Opaque root_lookup.
Import QlF Qes Qdd Qcr QbH Qcg Qav Qfa Qfm QJ Qe3 Qap Qbq QhC QaR Qbw QmH Qad Qax Qgt QmU Qo8.
Local Opaque root_lookup.
  Definition depth:N:=8000000.
    Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(Yru(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybr s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=Yru gs<=n.
Lemma fits_other n gs key v:YaD5 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,Yru;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@Yta(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybr s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(Yql(fits(Yru(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaD YF q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YF(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaW in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(YaD YF q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaD YF p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YF(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YF(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YF(While g body)+(YF(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaD YF body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(YaD YF(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg2 p)(excludes_site YmN YmT p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg2 p=true ->excludes_site YmN YmT p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/Yru(globals s)=1+w2n Yy).
{ unfold Yru;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(YhV p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold Yru in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6P(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@Yta(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6Q _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=Yru(globals t)<=Yru(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yql(fits(Yru(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->exists body ls rt rv z y,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite Yex in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdU _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,Yru;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yac p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yac p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n p));lia|].
destruct(N.ltb_spec(w2n Yy)(1+w2n Yy));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body&ls&rt&rv&z&y& (vs&Args&L&Ck) &B&Q&G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as<- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as<- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YI _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+injection A as<- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
*injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply lift_mono in Le;unfold room in*;lia.
*exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st&y&Q).
destruct(Yqz _ _ _ _ Q)as(z&_&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs&Args&L&Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as<- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as<-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2&l2&rt2&rv&u&y& (vs2&Args2&L2&Ck2) &B2&Q&G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as<- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as<-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YI _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply lift_mono in Le;unfold room in*;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs&Args&L&Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(Yru(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:Yik root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>YiW(YF p)(heap_quote b) |DecCall _ _ f args b=>match bodies f with Some u=>YiW(YF p)(Yog(Some u)(heap_quote b))|None=>if grows f then YiW(YF p)(Yog(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>YiW 1(Yog(heap_quote a)(heap_quote b)) |If _ a b=>YiW(YF p)(YyJ N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YF p)else None|None=>None end else match bodies f with Some u=>Some(YF p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs&_&L&_);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma args_take(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(alloc_bytes f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold alloc_bytes.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs&Args&L&Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as<-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YQL root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_seq.
+exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as<-.
apply pays_if.
+intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc; [|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as<-;apply pays_body_call;intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as<-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite<-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_body_bind C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
*intros body ls rt Enter;pose proof Enter as(vs&_&L0&_);pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_&&_)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as<-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(args_take s _ _ M Gr)_ M)|apply N.le_refl].
*intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
*intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.
  Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:framed_stride i b=Some 1 ->L<2^63 -> (forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) -> (forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->framed_stride i b=Some 1 ->paid C root start b row ->reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos/\reached root start(While(below i e)b)st/\mapped st/\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v&Idx&Le&Here&Map&Up& ->)G Nz Ck Run Ok.
pose proof(YkKo st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(Yas1 _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End QdqR.
Module QdqS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Import panLang.
Import Qes Qa1 Qbw Qbq QQ QT QaB QJ Qi2 Qaz.
Import Ast.
Import Q6R Qo1 QoK Qa7q.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT Qa1 QU QaN QJ QaB QQ Qbq.
Import Parameters SourceSemantics.
Import Qi2 Qad Qax ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ QbX Qbb QqB QaO Qa7x Qa7w Qa81 Q6R.
Import alignment.
Import Qa86 Qa7r Qo1 Qsr QpA QeT QaP Qbw QnV Q0y Qa8Y Qa87 Qas Qa8Z Qa82 QU.
Import SourceSemantics.
Import QwY Qa8c Qa8f Qa8v Qa8n QpA Qsr Qo1.
Import Qa8g QnC Qrg.
Import Qa7r Qa8K Qa8o Qa8M Qa8x Qa90 Qaey Qa8P Qa8L Qa7w QoK Qa7q Q6R Qax Qes QdqR.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->QhC.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbEx.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->evaluate(YbGY,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold YwL in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbEj(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(Yru(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YI _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbEy in Run;pose proof(alloc_takes(strlit "buf")One YbEx buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbGX entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcU s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=Yn7 n f.
Proof. unfold Yn7;destruct(YbH6 n f)eqn:B;[lia|]. pose proof(YbH5 n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ype s compact clen cf ->Ype s value vlen vf ->eval s(Yjt 48)=Some(ValWord value) ->eval s(Yjt 56)=Some(ValWord vlen) -> (forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=Yn7 clen cf+Yn7 vlen vf ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YzQ 2 YPk)(Seq(YzQ 3 YP3)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 2 YPk)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbHu _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 3 YP3)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbHu _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Yn7 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ype s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yjt 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y5O frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (YVu child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Yn7 clen cf+w2n(Y14 child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(Yn7 clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40(n2w(Yn7 clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YzQ 2 YPk)(Seq(YzQ 3 YP3)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 2 YPk)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Yn7 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YzQ evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YPk,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yjt 48)=eval s(Yjt 48))by(apply(YRB s entry node 48 Node Ne);reflexivity).
destruct(YbJy entry mid(Yn7 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y4e entry child=Y14 child tag len)by(unfold Y4e,YbJ7,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YPk=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YPk Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 3 YP3)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YzQ evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YI _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJK child tag len in let sz:=YbJM width 0 16 in mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Yn7 vlen vf+9<dimword 64 ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJO frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+Yn7 vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YzQ 2 YPk)(Seq(YzQ 3 YP3)YbGY),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 2 YPk)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YwL(n2w 0)).
{ unfold entry,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YzQ evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdE _ _ _ _ _(fun a b v R=>YuF(YzQ 3 YP3)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YzQ evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YP3,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s entry node i Node Ne);reflexivity).
pose proof(YbJn entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbJo entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YP3 eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YP3 eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Ype mid value vlen vf)by(apply(Y3g s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YI _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->YbHz s fr node ->evaluate(YzY,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK2 s fr node ->evaluate(YzY,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK1(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbK0;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->YbK9 s fr node ->evaluate(YzY,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbHa _ _ _ _ _ _ _ _ _ _ YbGd L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbJb(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbJd _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbJc _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdOM root start ->mapped u ->reached root start Y8W u ->Yk4 u sp(fr::rest) ->evaluate(YzY,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]); [exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdqS.
Module QdqT.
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
Import QT QU QN Qbb QaZ Qas QQ Qgn.
Import alist.
Import QaB QJ QU QaZ Qf1 Qaf QQ Qap QaA QmQ Qyf Qb5 QbY Qbq Qlx Qgr QdK8 QdKD QnC Qfc.
Import panSem.
Import QN QU Qbq QQ QT QaB Qlx QoH QJ Qap Qa7e Qaf QaN.
Import QnC Qa8P Qas.
Import panProps.
Import Qgn Qao Qbb QaZ Qlx Qc8 Qa6 Qf1.
Import Parameters.
Import QtK.
Import ProtectedGlobal QnC Qa2.
Import Qas QyA QdqQ QdKD Qa8P Qa8L Qs0 Qa8O Qa7s QoH Qyf Qaey QaJL Qmz QdqR QdqS.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition nd_e:exp 64:=match Yiw with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match Yiw with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:Yiw=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq YsT Y8W)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table YsT with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YNo with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table YsT=Some scan_price/\cell_body walk_table YNo=Some push_price/\ arena_check grows YsT=true/\arena_check grows YNo=true/\arena_check grows YcA2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YF Y8W+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows Yiw=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price Yiw YsT nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Ybr(set_var k v s)q n) ->Ybr s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(YpU k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->Ybr s p b ->Ybr s(If e p q)(YF(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite YaW in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?YaW in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaD YF p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold YiW in K;cbn[option_map]in K;assert(Eq:k=YF(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdOM root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start Yiw s ->mapped s ->Y7 s ->Yk4 s sp(q::rest) ->evaluate(Yiw,s)=(None,t) ->source_work YF Yiw s=Some k ->exists next after,Yk4 t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown Yiw s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(Yhi _ _ _ Read)as(node& ->).
destruct(YdV _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(Yhi _ _ _ Tag)as(kd& ->).
destruct(YdV _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(YdV _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya1 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry Ybv q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:Yk4 entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start Y8W mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbI3 entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YI _ _ _ _ Scan Me)as Mm.
pose proof(grown YsT entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcU s _ _))with(room last)in Mono|-*.
destruct(YbI4 entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold Y8W in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb6X)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-   pose proof(YbHx mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbI6;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya1 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcA2 fin last None G3(YI _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-   assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,Yk4 last next(new::q::rest)).
{ destruct(YbFa entry mid YsT _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbP _ _(YbL _ 4)YsT(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbFn mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbI6;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:Ybr s Yiw push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply YyC;[exact(fun r1 t1 k1 E1 N1 W1=>Ykb1 F _ _ _(Ykb7 F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(YsT,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold Y8W;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>Ykb1 F _ _ _(Ykb7 F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdqT.
Module QdqU.
Import QnC.
Import Qg1 Qmo.
Import Qaey SiteTracker QT Qab QQ.
Import Qqm Qbr QaX Qa5 QaR Qcw QN Qao QaI QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qer Qa3 QaI.
Import QT QN QQ Qas Qa5 QaMx QJ Qg1 Qmo.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qas QQ Qad.
Import alist.
Import QJ Qf1 Qiz QQ Qap QbP QaA QmQ QbY Qlx Qgr QdK8 QdKD QnC Qfc.
Import panSem.
Import Qad QN Qes QQ QT Qlx QJ Qiz Qap Qa7e QaN.
Import QnC Qa8P Qas Qoz.
Import panProps.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qas QyA QdqQ QdKD Qa8P Qoz Qaey QdqT QfC QwW QdqR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rate:N:=10000000000000.
Local Opaque walk_table Yiw.
Fixpoint straight(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Seq x y|If _ x y=>straight x&&straight y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|While _ b=>straight b|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBd _ H _ _ _ E)|discriminate H].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st ->E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as<- _;exact I].
destruct(negb _);[|injection E as<- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as<- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+destruct out;try contradiction;injection E as<- _;exact I.
+pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight Yiw=true/\straight(While Yi4 Yiw)=true.
Proof. Local Transparent Yiw. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yiw.
  Lemma Ylc5 {F} (s u:state 64 F):Y7 s ->Y7 u ->room u+2<=room s ->room u+8<=room s.
Proof.
intros(p&f&g&(P&_)&_&L&_&_&_&A&_) (q&h&i&(Q&_)&_&U&_&_&_&B&_).
apply aligned_iff in A;apply aligned_iff in B.
change(w2n p mod 8=0)in A;change(w2n q mod 8=0)in B.
change(w2n p<=w2n Yy)in L;change(w2n q<=w2n Yy)in U.
unfold room,lift,Yru;rewrite P,Q;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)L),(proj2(N.leb_le _ _)U).
rewrite(proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n p))), (proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n q))).
pose proof(N.div_mod(w2n p)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n q)8 ltac:(discriminate));lia.
Qed.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YF(While Yi4 Yiw)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yi4.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdOM root start.
Hypothesis Size:YbFk root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:Yk4 s sp frames ->eval s Yi4=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Yi4.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Yi4 Yv8 eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:Yk4 s sp[] ->eval s Yi4=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Yi4 Yv8 eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Yi4.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yi4 Yiw)s ->mapped s ->Y7 s ->Yk4 s sp frames ->evaluate(While Yi4 Yiw,s)=(None,t) ->source_work YF(While Yi4 Yiw)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yi4)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Yiw,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaD YF Yiw(dec_clock s))as[j J].
rewrite<-?YaW,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound Yiw P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[YkU]in W;destruct(YaD YF(While Yi4 Yiw)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yi4 Yiw)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbGk(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply Ylc5;[exact Ar|exact(YbGk(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YiW Yog YyJ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yi4 Yiw)s ->mapped s ->Y7 s ->Yk4 s q[q] ->pays rate s(While Yi4 Yiw)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdqU.
Module QdqV.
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
Import Qbu Qap QN QT QQ Qbe Qb5 QaA.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Section Reference.
Context {F:Type}.
Variable prices:mlstring->option N.
Hypothesis Env:@Ydp F prices.
Hypothesis Hashed:prices(strlit "node_hash_cached")=Some 3322741437916.
Hypothesis Fail:prices(strlit "mpt_fail")=Some 5.
Lemma body_at(s:state 64 F)f args body ls rt n:mapped s ->prices f=Some n ->QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body n.
Proof.
intros M H(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
exact(Env _ ps b sh n D H(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W).
Qed.
Lemma short(s:state 64 F)a b c w:mapped s ->eval s c=Some(ValWord w) ->w2n w<=32 ->YF(Call(Some(None,None))(strlit "memcpy")[a;b;c])<=100 ->Qb5.Ybr s(Call(Some(None,None))(strlit "memcpy")[a;b;c])1200.
Proof.
intros M C L S.
refine(Qdc2.work_most s _ _ _(QQz.flat_call s _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_).
- intros body ls rt En;exact(Qdc7.copy_at s a b c w 32 body ls rt M C L ltac:(discriminate)En).
- apply N.le_trans with(100+(38+96*(32/8+7)));[apply N.add_le_mono_r;exact S|vm_compute;discriminate].
Qed.
Lemma small(s:state 64 F)w:eval s(Cmp Lower(Var Local(strlit "rl")) (panLang.Const(n2w 32)))=Some(ValWord w) ->w<>n2w 0 ->exists n,eval s(Var Local(strlit "rl"))=Some(ValWord n) /\w2n n<=32.
Proof.
intros G Z;cbn[eval lookup_kvar]in G|-*.
destruct(FLOOKUP(locals s)(strlit "rl"))as[[[n]|x|x y]|]eqn:V;try discriminate G.
exists n;split;[reflexivity|].
assert(A:w=if word_lo n(n2w 32)then n2w 1 else n2w 0).
{ cbn[ValWord word_cmp]in G;destruct(word_lo n(n2w 32));injection G as<-;reflexivity. }
destruct(word_lo n(n2w 32))eqn:C;[|contradiction].
rewrite word_lo_w2n in C;apply N.ltb_lt in C;change(w2n n<32)in C;lia.
Qed.
Local Ltac quiet M:=apply Qdc7.YlI1; [exact M|vm_compute;reflexivity].
Local Ltac chain s M a b:=refine(Qdc2.work_most s _ _ _(QQz.flat_seq s _ _ a b _ _)_); [|let u:=fresh "u" in let E:=fresh "E" in intros u E;pose proof(YI _ _ _ _ E M)as MapNext|vm_compute;discriminate].
Local Ltac choose s n:=refine(Qdc2.work_most s _ _ _(Qdc5.flat_if s _ _ _ n _ _)_); [intros w G Z|intros|vm_compute;discriminate].
Local Ltac copy32 s M:=refine(Qdc2.work_most s _ _ _(QQz.flat_seq s _ _ 1200 30 _ _)_); [refine(short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate|intros y Y;quiet(YI _ _ _ _ Y M)|vm_compute;discriminate].
Theorem Ylc6: @Yb9 F YF(Yh guestFn_node_write_ref)3322741447916.
Proof.
intros s r t k M E Nt W.
enough(A:Qb5.Ybr s(Yh guestFn_node_write_ref)3322741447916)by exact(A r t k E Nt W).
unfold Yh,guestFn_node_write_ref;cbn[body].
chain s M 100 3322741447800;[quiet M|].
rename MapNext into M1.
chain u M1 1600 3322741446000.
- choose u 1500;[|quiet M1].
chain u M1 100 1300;[quiet M1|].
copy32 u0 MapNext.
- rename MapNext into M2.
chain u0 M2 100 3322741445800.
+choose u0 50;[|quiet M2].
refine(Qdc2.work_most _ _ _ _(QQz.flat_call u0 _ _ _ 5(or_intror eq_refl)_)_); [intros;eapply body_at; [eassumption|first[exact Fail|exact Hashed]|eassumption]|vm_compute;discriminate].
+rename MapNext into M3.
refine(Qdc2.work_most u1 _ _ _(Qdc6.YNp u1 _ _ _ _ 3322741445700 _)_);[|vm_compute;discriminate].
intros rp R;refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _ 3322741445600 _)_);[|vm_compute;discriminate].
intros rl L.
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M3.
chain entry Me 1500 3322741444000.
*choose entry 1400;[|quiet Me].
destruct(small entry w G Z)as(n&N&Bound).
chain entry Me 1200 100;[refine(short entry _ _ _ n Me N Bound _);vm_compute;discriminate|quiet MapNext].
*rename MapNext into M4.
refine(Qdc2.work_most _ _ _ _(QQz.flat_bind u2 _ _ _ _ _ 3322741437916 2000 _ _)_);[| |vm_compute;discriminate].
-- intros;eapply body_at; [eassumption|first[exact Fail|exact Hashed]|eassumption].
-- intros p ls rt v z En Run.
match goal with|-Qb5.Ybr ?st _ _=>set(last:=st)end.
assert(Ml:mapped last)by exact(YI _ _ _ _ Run M4).
chain last Ml 100 1500;[quiet Ml|].
copy32 u3 MapNext.
Qed.
End Reference.
End QdqV.
Module QdqW.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ Qf1 Qaf Qiz Qbu Qpo QQ Qap Qnz QmQ QbY QbQ Qbe Qlx QcO Qgr QdK8 Qyh QdKD QdKE QnC Qfc QoO.
Open Scope N_scope.
Import QyA.
Import QdqQ QdqV.
Definition ref_price:N:=3322741447916.
Lemma Ylc7 F:@Yb9 F YF(Yh guestFn_node_write_ref)ref_price.
Proof.
refine(Ylc6 _(Ylc2 F)_ _);vm_compute;reflexivity.
Qed.
Definition short_table:=YNf|+ (strlit "node_write_ref",ref_price).
Lemma short_table_sound F:@Ydp F(YaN short_table).
Proof.
exact(YlN _ _ _ _ _ _(Ylc2 F)Ylc3(Ylc7 F)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))Yiw with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))Yiw=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque short_table sharp_rows.
Theorem walk_row_work F:@Yb9 F YF Yiw walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykb1 F _ _ _ _ B).
exact(YlN _ _ _ _ _ _(short_table_sound F)finish_decl(Ykb1 F _ _ _(short_table_sound F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbFg.
Theorem sharp_walk_work {F} root(start:state 64 F):YbFk root start ->Yb0 root start(While Yi4 Yiw)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yi4 Yiw)st/\mapped st/\ ((~Yb0L Yi4 st/\j=0) \/exists ptr chain,Yk4 st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbFh _ _ _ Layout);nia].
eapply(YnU YF Yi4 Yiw inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0L Yi4 st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbFh _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1E Yiw eq_refl F _ _ Body).
- assert(Next:reached root start(While Yi4 Yiw)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0L Yi4 u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFj;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbFg))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbFg.
Theorem fill_covered:Yjq(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ybn _ _ _(Yae _ _ Ykb3 Ykb2));intros input ctxt s0 k(Env&Size).
refine(YVI _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QdqW.
Module QdqX.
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
Import QN QaA QT QJ QlF QdqR QdqQ QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition hash_rate:N:=110000000000.
Definition nothing(_:mlstring):option N:=None.
Definition hash_code:=Yh guestFn_node_hash_cached.
Definition hash_fee:N:=Eval vm_compute in match heap_quote hash_rate(YaN YNf)no_marks nothing hash_code with Some n=>n|None=>0 end.
Print hash_fee.
Lemma Ylc8:heap_quote hash_rate(YaN YNf)no_marks nothing hash_code=Some hash_fee.
Proof. vm_compute;reflexivity. Qed.
Theorem hash_paid {F} root(start:state 64 F):paid hash_rate root start hash_code hash_fee.
Proof.
assert(Env:Yik root start(YaN YNf)).
{ intros f ps b sh n D P;apply YdP;exact(Ylc2 F _ _ _ _ _ D P). }
refine(quote_marks hash_rate root start _ Env no_marks nothing _ _ _ _ Ylc8).
- intros;discriminate.
- intros q m I;vm_compute in I;contradiction.
Qed.
End QdqX.
Module QdqY.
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
Import QN QQ QaA QT QJ QmH QdqR QdqQ QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdqV QdqX.
Definition Ylc9(p:prog 64):option N:=match p with|If(Cmp Lower _ _)_ _=>Some 1500|Call _ f _=>if bool_decide(f=strlit "memcpy")then Some 1200 else None|_=>None end.
Definition YlcA f:=if bool_decide(f=strlit "memcpy")then None else YaN YNf f.
Definition hash_only f:=if bool_decide(f=strlit "node_hash_cached")then Some hash_fee else None.
Definition ref_body:=Yh guestFn_node_write_ref.
Definition YlcB:N:=Eval vm_compute in match heap_quote hash_rate YlcA Ylc9 hash_only ref_body with Some n=>n|None=>0 end.
Print YlcB.
Lemma YlcC:heap_quote hash_rate YlcA Ylc9 hash_only ref_body=Some YlcB.
Proof. vm_compute;reflexivity. Qed.
Lemma YlcD:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(hash_code,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlcE:list(prog 64*N):= [(Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "dst");panLang.Const(n2w 1)];panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 24)]);panLang.Const(n2w 32)],1200); (If(Cmp Lower(Var Local(strlit "rl")) (panLang.Const(n2w 32))) (Seq(Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "dst");Var Local(strlit "rp");Var Local(strlit "rl")]) (panLang.Return(Var Local(strlit "rl"))))panLang.Skip,1500); (Call(Some(None,None))(strlit "memcpy")[Op asm.Add[Var Local(strlit "dst");panLang.Const(n2w 1)];Var Local(strlit "h");panLang.Const(n2w 32)],1200)].
Lemma YlcF:marked_regions Ylc9 ref_body=YlcE.
Proof. vm_compute;reflexivity. Qed.
Theorem YlcG {F} root(start:state 64 F):paid hash_rate root start ref_body YlcB.
Proof.
assert(Env:Yik root start YlcA).
{ intros f ps b sh n D P;unfold YlcA in P;destruct(bool_decide _)in P;[discriminate|].
apply YdP;exact(Ylc2 F _ _ _ _ _ D P). }
refine(quote_marks hash_rate root start _ Env Ylc9 hash_only _ _ _ _ YlcC).
- intros f ps p sh n s D B R M;unfold hash_only in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite YlcD in D;injection D as _<- _.
exact(hash_paid root start s R M).
- intros q m I;rewrite YlcF in I;unfold YlcE in I.
destruct I as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-;intros s R M; (refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)_ M _);[vm_compute;reflexivity|]).
all:try solve[refine(short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate].
refine(Qdc2.work_most s _ _ _(Qdc5.flat_if s _ _ _ 1400 _ _)_);[|intros;apply Qdc7.YlI1;[exact M|vm_compute;reflexivity]|vm_compute;discriminate].
intros w G Z;destruct(small s w G Z)as(n&N&Bound).
refine(Qdc2.work_most s _ _ _(QQz.flat_seq s _ _ 1200 100 _ _)_).
+refine(short s _ _ _ n M N Bound _);vm_compute;discriminate.
+intros t E;apply Qdc7.YlI1;[exact(YI _ _ _ _ E M)|vm_compute;reflexivity].
+vm_compute;discriminate.
Qed.
End QdqY.
Module QdqZ.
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
Import QN QQ QaA QT QJ QmH QlF QdqR QdqQ QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdqX QdqY QmU QdKD.
Definition finish_code:=Yh guestFn__node_rlp_finish.
Definition YlcH(p:prog 64):option N:=match p with|Dec i _ _ _=>if(bool_decide(i=strlit "j") ||bool_decide(i=strlit "i"))%bool then Some 0 else None|_=>None end.
Definition item i:=fst(List.nth i(marked_regions YlcH finish_code) (panLang.Skip,0)).
Definition reading:=item 0%nat.
Definition writing:=item 1%nat.
Definition YkMd:=match writing with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition row:=loop_part YkMd.
Definition ending:=match YkMd with Seq _ q=>q|_=>panLang.Skip end.
Definition stop:exp 64:=panLang.Const(n2w 16).
Definition write_guard:=below(strlit "j")stop.
Lemma YlcI:writing=Dec(strlit "j")One(panLang.Const(n2w 0))(Seq(While write_guard row)ending).
Proof. vm_compute;reflexivity. Qed.
Definition reference f:=if bool_decide(f=strlit "node_write_ref")then Some YlcB else None.
Definition quote p:=heap_quote hash_rate(YaN YNf)no_marks reference p.
Definition price_of p:=match quote p with Some m=>m|None=>0 end.
Definition row_fee:=Eval vm_compute in price_of row.
Definition YlcJ:=Eval vm_compute in price_of ending.
Definition YlcK:=Eval vm_compute in YU0(panLang.Const(n2w 0)) (1+(scan_cost write_guard row row_fee 16+YlcJ)).
Definition read_fee:=Eval vm_compute in match cell_body YNf reading with Some n=>n|None=>0 end.
Definition ranges(p:prog 64):option N:=match p with|Dec i _ _ _=>if bool_decide(i=strlit "j")then Some YlcK else if bool_decide(i=strlit "i")then Some read_fee else None|_=>None end.
Definition YlcL:=Eval vm_compute in match heap_quote hash_rate(YaN YNf)ranges reference finish_code with Some n=>n|None=>0 end.
Eval vm_compute in(row_fee,YlcJ,read_fee,YlcK,YlcL).
Lemma YIA:quote row=Some row_fee/\quote ending=Some YlcJ/\ cell_body YNf reading=Some read_fee/\heap_quote hash_rate(YaN YNf)ranges reference finish_code=Some YlcL/\ marked_regions ranges finish_code=[(reading,read_fee);(writing,YlcK)] /\framed_stride(strlit "j")row=Some 1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlcM:paid hash_rate root start row row_fee ->paid hash_rate root start ending YlcJ ->paid hash_rate root start writing YlcK.
Proof.
intros Row Last s R M;rewrite YlcI in R|-*;change YlcK with(YU0(panLang.Const(n2w 0)) (1+(scan_cost write_guard row row_fee 16+YlcJ)));apply pays_dec;intros v Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[eval]in Z;injection Z as<-.
apply pays_seq.
- pose proof YIA as(_&_&_&_&_&Step).
refine(counted_pays hash_rate root start _(strlit "j")stop row(n2w 16)row_fee 16 Step _ _ _ Step Row _ _ _ _ _).
+vm_compute;reflexivity.
+intros;reflexivity.
+intros;reflexivity.
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YAt.
+reflexivity.
+exact(N.le_refl 16).
- intros u Run;exact(Last u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
End Cost.
End QdqZ.
Module Qdqa.
Import QnC.
Import Qg1 Qmo.
Import Qaey SiteTracker QT Qab QQ.
Import Qqm Qbr QaX Qa5 QaR Qcw QN Qao QaI QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qer Qa3 QaI.
Import QT QN QQ Qas Qa5 QaMx QJ Qg1 Qmo.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qas QQ.
Import alist.
Import QJ Qf1 Qiz QQ Qap QbP QaA QmQ QbY Qlx Qgr QdK8 QdKD QnC Qfc.
Import panSem.
Import QN QQ QT Qlx QJ Qiz Qap Qa7e QaN.
Import QnC Qa8P Qas Qoz.
Import panProps.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qas QyA QdqQ QdKD Qa8P Qoz Qaey QdqT QfC QwW QdqR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdqU QdqW.
Definition rate:N:=7000000000000.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yi4.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdOM root start.
Hypothesis Size:YbFk root start.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yi4 Yiw)s ->mapped s ->Y7 s ->Yk4 s sp frames ->evaluate(While Yi4 Yiw,s)=(None,t) ->source_work YF(While Yi4 Yiw)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yi4)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Yiw,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaD YF Yiw(dec_clock s))as[j J].
rewrite<-?YaW,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound Yiw P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[YkU]in W;destruct(YaD YF(While Yi4 Yiw)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yi4 Yiw)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbGk(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply Ylc5;[exact Ar|exact(YbGk(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
pose proof(QdqW.walk_row_work F(dec_clock s)None u j M B ltac:(discriminate)J)as Bill.
assert(Kq:k=4+(j+h))by(cbn[option_map YiW Yog YyJ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yi4 Yiw)s ->mapped s ->Y7 s ->Yk4 s q[q] ->pays rate s(While Yi4 Yiw)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End Qdqa.
Module Qdqb.
Import QnC Qaex.
Import QahF Qafb Qaff.
Import QafH Qg1 Qmo QafI Qafa.
Import Qaey SiteTracker QT Qab QQ Qaw Qah.
Import QcN QzR QcO Qqm Qbr QaX Qgp Qa5 QaR Qcw QG QN Qao QaI QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QahF QC5.
Import Qaqo QafI Qer QfP Qa3 QaI.
Import QT QN QQ Qah Qaw Qas Qa5 QaMx QJ QG Qg1 Qmo.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QEb.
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
Import QT QN Qbb Qas QQ.
Import alist.
Import QJ Qf1 Qiz QQ QaA QmQ QbY Qa6Q Qlx QG QcN QcO Qgr QdK8 QdKD QnC Qfc Qaw Qah.
Import panSem.
Import QN QQ QT Qlx QJ Qiz Qa7e QG QaN.
Import Qaev QnC Qa8P QqX Qas.
Import panProps.
Import Qao Qbb Qlx Qi8 Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qas QyA QdKD Qa8P Qaex Qaev Qaey QqX Qa6Q QfC.
Import QlF QmH Qdqa QdqR.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y7 st) /\ YdOM QG.entry_call start/\YbI5 QG.entry_call start/\YbFk QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YkKl)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydwf input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdPk(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQU input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdPh start M B Sites)as Fill;pose proof(YdON QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdOL start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YDL with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YDL=Seq(While Yi4 Yiw)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YDL,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ybn _ _ _(Yae _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YDL tail_price).
{ intros s R M;destruct(YdO4 start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb1Z P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End Qdqb.
Module Qdqc.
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
Import QN QQ QaA QT QJ QlF QdqR QdqQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdqX QdqY QdKD QdqZ.
Section Price.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlcN f ps p sh n s:FLOOKUP Yi f=Some(ps,(p,sh)) ->reference f=Some n ->reached root start p s ->mapped s ->pays hash_rate s p n.
Proof.
intros D B R M;unfold reference in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite Ylc3 in D;injection D as _<- _.
exact(YlcG root start s R M).
Qed.
Lemma priced p n:quote p=Some n ->paid hash_rate root start p n.
Proof.
intros Q;refine(quote_marks hash_rate root start _ _ no_marks reference YlcN _ _ _ Q).
- intros f ps b sh k D P;apply YdP;exact(Ylc2 F _ _ _ _ _ D P).
- intros q m I;rewrite Qdqb.no_regions in I;contradiction.
Qed.
Theorem finish_paid:paid hash_rate root start finish_code YlcL.
Proof.
destruct YIA as(R&T&Read&Price&Parts&Step).
refine(quote_marks hash_rate root start _ _ ranges reference YlcN _ _ _ Price).
- intros f ps b sh k D P;apply YdP;exact(Ylc2 F _ _ _ _ _ D P).
- intros q m I;rewrite Parts in I;destruct I as[Eq|[Eq|[]]];injection Eq as<- <-.
+intros s _ M;refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)_ M _);[vm_compute;reflexivity|].
intros r t k;exact(Ykb1 F _ _ _(Ylc2 F)Read s r t k M).
+exact(YlcM root start(priced _ _ R)(priced _ _ T)).
Qed.
End Price.
End Qdqc.
Module Qdqd.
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
Import QN QaA QT QJ QmH QdqR QdqQ QbQ.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdqX QdKD QdqZ.
Import Qdqc Qlx Qa7s QoH QyA QdqT.
Definition YlcO(p:prog 64):option N:=match p with|If(Cmp Equal _ _)_ _=>Some scan_price|DecCall _ _ _ _ _=>Some push_price|_=>None end.
Definition YlcP f:=if bool_decide(f=strlit "_node_rlp_finish")then Some YlcL else None.
Definition row_fee:=Eval vm_compute in match heap_quote hash_rate(YaN YNf)YlcO YlcP Yiw with Some n=>n|None=>0 end.
Print row_fee.
Lemma YlcQ:heap_quote hash_rate(YaN YNf)YlcO YlcP Yiw=Some row_fee/\ marked_regions YlcO Yiw=[(YsT,scan_price);(YNo,push_price)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem row_paid {F} root(start:state 64 F):paid hash_rate root start Yiw row_fee.
Proof.
destruct YlcQ as(Price&Marks).
refine(quote_marks hash_rate root start _ _ YlcO YlcP _ _ _ _ Price).
- intros f ps b sh k D P;apply YdP;exact(Ylc2 F _ _ _ _ _ D P).
- intros f ps p sh n s D B R M;unfold YlcP in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite finish_decl in D;injection D as _<- _.
exact(finish_paid root start s R M).
- intros q m I;rewrite Marks in I;destruct arms_checked as(Scan&Push&G1&G2&G3).
destruct I as[Eq|[Eq|[]]];injection Eq as<- <-;intros s _ M.
+refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)G1 M _).
intros r t k;exact(Ykb1 F _ _ _(Ykb7 F)Scan s r t k M).
+refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)G2 M _).
intros r t k;exact(Ykb1 F _ _ _(Ykb7 F)Push s r t k M).
Qed.
End Qdqd.
Module Qdqe.
Import QnC.
Import Qg1 Qmo.
Import Qaey SiteTracker QT Qab QQ.
Import Qqm Qbr QaX Qa5 QaR Qcw QN Qao QaI QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qer Qa3 QaI.
Import QT QN QQ Qas Qa5 QaMx QJ Qg1 Qmo.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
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
Import QT QN Qbb Qas QQ.
Import alist.
Import QJ Qf1 Qiz QQ Qap QbP QaA QmQ QbY Qlx Qgr QdK8 QdKD QnC Qfc.
Import panSem.
Import QN QQ QT Qlx QJ Qiz Qap Qa7e QaN.
Import QnC Qa8P Qas Qoz.
Import panProps.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qas QdKD Qa8P Qoz Qaey QdqT QfC QwW QdqR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdqU QdqX Qdqd.
Definition rate:N:=450000000000.
Lemma rate_checked:row_fee+push_row+8+8*hash_rate<=8*rate/\ row_fee+A*YbFg+hash_rate*depth<=rate*depth/\hash_rate<=rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque row_fee push_row hash_rate rate depth Yi4 YbFg.
Lemma reserve {F} (s:state 64 F)sp frames:Yk4 s sp frames ->row_fee+A*N.of_nat(List.length frames)+hash_rate*room s<=rate*room s.
Proof.
intros P;destruct rate_checked as(_&R&H).
pose proof(YbFh s sp frames P)as(_&Le);unfold walk_rank in Le.
assert(B:depth<=room s)by(unfold room;lia).
pose proof(N.mul_le_mono_l _ _ A(N.le_trans _ _ _(N.le_add_l _ _)Le));nia.
Qed.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbI5 root start.
Hypothesis Sites:YdOM root start.
Lemma walk_total:forall c(s t:state 64 F)sp frames k r,clock s=c ->reached root start(While Yi4 Yiw)s ->mapped s ->Y7 s ->Yk4 s sp frames ->evaluate(While Yi4 Yiw,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While Yi4 Yiw)s=Some k ->k+left rate r t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&High).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k r Ck Here M Ar Packed E Nt W.
pose proof(reserve s sp frames Packed)as Hold.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yi4)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<- <-;cbn[left List.length N.of_nat];lia. }
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Yiw,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaD YF Yiw(dec_clock s))as[j J].
rewrite<-?YaW,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
pose proof(row_paid root start(dec_clock s)Inside M res u j B)as Paid.
change(room(dec_clock s))with(room s)in Paid.
destruct res as[res|].
{ pose proof(straight_sound Yiw(proj1 walk_plain)_ _ _ B)as Bad.
destruct res;try contradiction;injection E as<- <-;specialize(Paid Nt J);cbn[YkU YiW Yog YyJ option_map]in W;assert(Kq:k=4+(j+0))by congruence;cbn[left]in*;lia. }
specialize(Paid ltac:(discriminate)J);cbn[left]in Paid.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[YkU]in W;destruct(YaD YF(While Yi4 Yiw)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yi4 Yiw)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h r eq_refl Next(YI _ _ _ _ B M) (YbGk(dec_clock s)u None M Ar B Logic.I)New E Nt H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply Ylc5;[exact Ar|exact(YbGk(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map YiW Yog YyJ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yi4 Yiw)s ->mapped s ->Y7 s ->Yk4 s q[q] ->pays rate s(While Yi4 Yiw)4.
Proof.
intros Here M Ar Packed r t k E Nt W.
pose proof(walk_total _ s t q[q]k r eq_refl Here M Ar Packed E Nt W);lia.
Qed.
End Loop.
End Qdqe.
Module Qdqf.
Import QnC Qaex.
Import QahF Qafb Qaff.
Import QafH Qg1 Qmo QafI Qafa.
Import Qaey SiteTracker QT Qab QQ Qaw Qah.
Import QcN QzR QcO Qqm Qbr QaX Qgp Qa5 QaR Qcw QG QN Qao QaI QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QahF QC5.
Import Qaqo QafI Qer QfP Qa3 QaI.
Import QT QN QQ Qah Qaw Qas Qa5 QaMx QJ QG Qg1 Qmo.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QEb.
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
Import QT QN Qbb Qas QQ.
Import alist.
Import QJ Qf1 Qiz QQ QaA QmQ QbY Qa6Q Qlx QG QcN QcO Qgr QdK8 QdKD QnC Qfc Qaw Qah.
Import panSem.
Import QN QQ QT Qlx QJ Qiz Qa7e QG QaN.
Import Qaev QnC Qa8P QqX Qas.
Import panProps.
Import Qao Qbb Qlx Qi8 Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qas QyA QdKD Qa8P Qaex Qaev Qaey QqX Qa6Q QfC.
Import QlF QmH Qdqe QdqR.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y7 st) /\ YdOM QG.entry_call start/\YbI5 QG.entry_call start/\YbFk QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YkKl)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydwf input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdPk(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQU input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdPh start M B Sites)as Fill;pose proof(YdON QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdOL start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition rate:N:=1600000000000.
Lemma YlcR {F} (s:state 64 F)p:pays Qdqe.rate s p 4 ->pays rate s p 4.
Proof.
intros P r t k E Nt W;pose proof(P r t k E Nt W)as X.
assert(T:4<Qdqe.rate/\ Qdqe.rate<=rate)by(vm_compute;split;[reflexivity|discriminate]).
destruct r as[r|];[destruct r|];cbn[left]in X|-*;try nia;assert(B:room t<=room s)by nia;nia.
Qed.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YDL with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YDL=Seq(While Yi4 Yiw)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YDL,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ybn _ _ _(Yae _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YDL tail_price).
{ intros s R M;destruct(YdO4 start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[apply YlcR;exact(walk_pays QG.entry_call start Protect Sites s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb1Z P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
Print root_paid.
End Qdqf.
Module Qdqg.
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
Import QU QT Qb5 QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ QiW Qyf Qb5 QlF Qes QJ Qe3 QhC QaR QmH Qo8 QdqR Qa6Q.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Lemma work_more {F}(s:state 64 F)p a b:Ybr s p a ->a<=b ->Ybr s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YU0(count_word "sw") (YU0 zero(1+((scan_cost(below(strlit "i") (var "cap"))Ytg r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(Yb6P(globals s))as H;destruct(_<? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(Yh guestFn_mpt_root)z ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
pose proof Yb1b as D0;revert D0 P;generalize(Yh guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _<- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkKz) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)Ytg) (fun r1=>bind(region_quote no_marks no_loops callee YEc) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YQb) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y2c root start L.
Hypothesis Env:Yik root start callee.
Hypothesis Wit:Yb0 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row Ytg YEc account_row YkKz YkL2 YQb scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkKy(YkL6 r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkL6;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YJY _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(YXu "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YMd;[discriminate|apply YAt].
+exact(YAt _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YI _ _ _ _ Run M)(YkL5 u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkKz t ->paid C root start YWX(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkKy(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YAt.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start Ytg r1 ->Yb0 root start YEc r3 ->Yb0 root start account_row r4 ->Yb0 root start YQb e ->Yb0 root start YHI(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybr s YHI(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSl root start);[exact R|];intros v V R1.
pose proof(YJY _ _ _ _ _ Tab Slot V)as ->.
apply(YSl root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YMd;[discriminate|apply YAt]).
rewrite E2 in R2|-*.
apply YyC.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")Ytg pos r1 L _ small _ _ _ Row1 _ M(YAt _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YXu "cap" Ytg pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkKp(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkKq;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YMd;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2J;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YEc YkKv pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(YXu "cap" YEc pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YAt|apply YMd;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSl root start);[exact R6|];intros av AV R7.
pose proof(YJY _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2J;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YQb apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(YXu "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YAt|apply YMd;[discriminate|apply YAt]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
Local Opaque region_quote heap_quote YHI YWX mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:marked_regions(mark_at "pass" a)Ytg=[(YWX,a)] /\ marked_regions(mark_at "cap" b)replay=[(YHI,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->Yb0 root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YQL root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YWX(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start Ytg r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQL root start _ _ replay n Env _ Q);apply YSN;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdqg.
Module Qdqh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ QlF QJ Qe3 Qap QhC QaR Qo8.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBU QcL QBd QDX QdKe QBR QAQ QdXX.
Import QdW QhL QrR QoU QaA.
Import finite_map.
Lemma YlcS {F} f cost P(s:state 64 F)vs body ls sh k r t: @spec_ok F f(QhL.priced cost P) ->mapped s ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YF body(set_locals ls(dec_clock s))=Some k ->k<=cost vs/\ match r with Some(panSem.Return v)=>P vs v|_=>True end.
Proof.
intros Tp M L Run Nt K.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
assert(Shapes:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
specialize(Tp ps b ret D(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s)) {|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|} vs(fun n=>n<=cost vs) (fun v _ n=>n<=cost vs/\P vs v)M(conj eq_refl(fun x=>eq_refl))eq_refl Shapes(conj(fun _ H=>H) (fun _ _ _ H A=>conj H A))r t k Run Nt K).
destruct r as[[]|];try solve[split;auto].
destruct Tp as(w&_&T);exact T.
Qed.
End Qdqh.
Module Qdqi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QN QQ Qap QJ Qb5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdW QrR QoU QaA.
Import finite_map.
Import Qdqh QU QT QN.
Import List.
Import extra.
Import ListNotations.
Lemma YlcT {F} (s:state 64 F)args body ls rt v z j:mapped s ->QJ.entry_call s(strlit "u256_to_be_min")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YF body(set_locals ls(dec_clock s))=Some j ->YEB 0 32 v.
Proof.
intros M(vs&_&L&_)E W;rewrite(proj1 M)in L.
exact(proj2(YlcS _ _ _ _ _ _ _ _ _ _ _(YhwZ F)M L E ltac:(discriminate)W)).
Qed.
Lemma YlcU {F} (s:state 64 F)x y name body ls rt n:mapped s ->Ya s name n ->w2n n<=32 ->QJ.entry_call s(strlit "rlp_encode_bytes") [x;y;Var Local name]body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body 1440.
Proof.
intros M N B(vs&A&L&_)r t k E Nt W;rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A.
assert(Shape:exists a b,vs=[a;b;ValWord n]).
{ revert A;generalize(eval s x),(eval s y);intros[a|][b|]Q;try discriminate Q;injection Q as<-;eauto. }
destruct Shape as(a&b& ->).
pose proof(proj1(YlcS _ _ _ _ _ _ _ _ _ _ _(YhwG F)M L E Nt W))as H.
change(k<=Yss(w2n n))in H;unfold Yss in H;lia.
Qed.
End Qdqi.
Module Qdqj.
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
Import QT Qb5 Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ Qb5 QlF QJ Qe3 Qap QhC QaR QmH Qo8 Qdqh QoU QdqR Qdqg QcL QBd QDX Qdqi QrR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Opaque root_lookup.
  Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall body ls rt v z j,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YF body(set_locals ls(dec_clock s))=Some j ->PostV v) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->mapped s ->pays C s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
End WithPost.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition mslot n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min")then Some n else None|_=>None end.
Definition hot_slot:=fst(List.hd(panLang.Skip,0) (marked_regions(mslot 0)slot_row)).
Definition enc_slot:=YkKs 1 hot_slot.
Definition make_slot:=YkKs 1 enc_slot.
Definition copy_slot:=YkKs 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[]end.
Definition enc_target:=match enc_slot with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition enc_source:=match enc_slot with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma slot_shapes:hot_slot=DecCall(strlit "n")One(strlit "u256_to_be_min")min_args enc_slot/\ enc_slot=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot/\ make_slot=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions(mslot n)slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=YF make_slot+(84+(b-C*40)).
Definition enc_fee C b:=YF enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=YF hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:Yik root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot(slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1&E2&E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C(YEB 0 32) (strlit "n")One(strlit "u256_to_be_min")min_args enc_slot s 10000(enc_fee C b)0 _(grows_takes s(strlit "u256_to_be_min")min_args M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(YlcT s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot u 1440(make_fee C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+intros body ls rt En;exact(YlcU u enc_target enc_source(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YAt) (proj2 Post)En).
+intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot m 84 b 40 _(args_take m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
*intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
*intros last t val ->Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End Qdqj.
Module Qdqk.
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
Import QT Qap QQ QN QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ QlF QJ Qe3 Qap QhC QaR QmH Qo8 QdqR Qdqg QcL QAW QB3 QBd QDX Qdqj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma mpt_code:YTF "mpt_from_witness" mpt_in.
Proof. unfold YTF;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)Ytg)).
Definition funding_tail:=YkKs 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)Ytg=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YWX,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YF funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y2c root start L.
Hypothesis Env:Yik root start callee.
Hypothesis Wit:Yb0 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YxX _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Definition low_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkKz) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)Ytg) (fun r1=>bind(region_quote no_marks no_loops callee YEc) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YQb) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y2c root start L.
Hypothesis Env:Yik root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Yb0 root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Yb0 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YQL root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YWX(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start Ytg r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQL root start _ _ replay n Env _ Q);apply YSN;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdqk.
Module Qdql.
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
Import QT QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 Qes QJ Qe3 QaO QhC QaR Qad Qo8 Qc6.
Import Classical.
Import QcL Qad QDX.
Import List.
Import QcL QdqR.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:Yeh C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le&Heap).
assert(Up:Qc6.room s+depth<=room s)by(unfold Qc6.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=Qc6.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low&H);destruct(YkUl low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(Yv7 t hq Hq Hi)as Eq;unfold Qc6.room,room,lift in*;destruct(N.ltb_spec(w2n Yy)(Yru(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in*;rewrite(Low eq_refl);nia.
Qed.
End Qdql.
Module Qdqm.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ QuM Qp5 Qjf Qe7 QCJ Qo8.
Local Opaque root_lookup.
Import QJ Qe3 Qap QhC QaR Qo8.
Local Opaque root_lookup.
Definition YlcV(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0%N|_=>extra end.
Section Step.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Definition YlcW(price:mlstring->option N):=forall f ps p sh a,FLOOKUP Yi f=Some(ps,(p,sh)) ->price f=Some a ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k<=a+YlcV r extra.
Lemma YlcX price:Yik root start price ->YlcW price.
Proof.
intros P f ps p sh a D A s r t k R M E Nt W.
exact(N.le_trans _ _ _(P _ _ _ _ _ D A _ _ _ _ R M E Nt W)(N.le_add_r _ _)).
Qed.
Definition fast_price(name:mlstring)(n:N)(price:mlstring->option N)(f:mlstring):=if bool_decide(f=name)then Some n else price f.
Lemma YlcY price:YlcW price ->forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YF body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Proof.
intros Env p s f args body ls rt a R M Cu Step(vs&_&L&_).
rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh a D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
End Step.
End Qdqm.
Module Qdqn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z Qgn Qa0X QaB Qa18 Qa6 Qa1D QdbP QdbO.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
Definition tally bytes fs mode:=48*bytes+439*chain_work fs+pending mode+221.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+875<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 1096;change(pending 1)with 875;destruct f;cbn[chain_work Ya9y];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\ tally(residual hp')fs' mode+875<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybv root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycw;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 875;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAI entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycw;[discriminate|exact Top']|split;[apply Ycw;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End Qdqn.
Module Qdqo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8t Q8U.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E Qgn Qa0X Qa19 QfC Qa1J Qdqn QdbO.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=48*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysa s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysa s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+221<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[chain_work Ya9y];change(pending 0)with 0;try change(pending 2)with 1096;lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysa s hp fp sp root fs mode ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+due mode<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoK in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(due 2)with 221;change(pending 2)with 1096;try change(pending 1)with 875;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAB s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(48*residual hp);split;[unfold tally;change(due 0)with 221;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[unfold tally,residual;cbn[chain_work Ya9y];change(due 0)with 221;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split].
Qed.
End Qdqo.
Module Qdqp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QdKZ QdKY QdKa QcL Qc6 QdpL.
Import QdbO Qdqn Qdqo QdIq QdZt QdbV QbY.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(res,t) ->res<>Some TimeOut ->source_work YF(snd Yis)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yis,s)=evaluate(other,s))by(apply Ym2;exact G).
rewrite A in E.
destruct(YaD YF other s)as[k K].
assert(B:@Yb9 F YF other other_price)by exact(YeF _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdbO Qdqn Qdqo.
Lemma scan_floor:floor_ok(snd Yis)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Hypothesis Fits:price<=87400000000000/\ 4800000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+48)/48.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Yv7 s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan s=Some k ->k+owed C r t<=YF witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykdh C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YeC _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YF witness_scan<=100000000000*due mode).
{ assert(S:YF witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Yv7 z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+221)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YF witness_scan)by(vm_compute;reflexivity).
assert(Spend:bank d+(j+YF witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+48))48 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(due mode)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End Qdqp.
Module Qdqq.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QsF QdIn QdZV QdZq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdZs Qad QcJO.
Lemma slice_cap(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=Yhb ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YhvM _ D)as[L U];unfold Yhb in N.
unfold YOa,Yco in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Yhws);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Yhwt F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Definition slices_cost:N:=1000+count_steps Yhb+540*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps Yhb+540*w2n i.
Theorem slices_price:@Yb9 F YF(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Yhws in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=Ykt _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yhb)by(eapply N.le_trans;[exact Sz|apply YkNT;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(Ye0(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End Qdqq.
Module Qdqr.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5Y Qv2 Qa3J Qa5Z Qa5X Qbe Qas QT QN QQ Qap QfC Qa0X Qbu QJ QdIq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QoO QdZV QdZq QdIn QsF.
Definition quick_read:=QdIq.capped_prices|+ (strlit "rlp_item",QdZs.item_cost) |+ (strlit "rlp_list_count",count_steps Yhb) |+ (strlit "rlp_list_to_slices",Qdqq.slices_cost) |+ (strlit "rlp_decode_fully",QdZr.decode_cost).
Definition capped_prices:=List.fold_left YkNf YkNg quick_read.
Lemma capped_prices_sound F:@Ydp F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkNi;unfold quick_read.
refine(YlN _ _ _ _ _ _ _ _(QdZr.decode_price F)).
refine(YlN _ _ _ _ _ _ _ _(Qdqq.slices_price F)).
refine(YlN _ _ _ _ _ _ _ _(QdZr.count_price F)).
refine(YlN _ _ _ _ _ _(QdIq.capped_prices_sound F)_(QdZs.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Ydr(YaN capped_prices) (snd Yis)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Ydr(YaN capped_prices) (snd Yis)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y1Y decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y1M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y79 F(strlit "_decode_witness_node") (Y1Y(decoder_from_row decoder_row))).
{ apply(YasZ _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasX F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(YafD _ _ _(capped_prices_sound F) (YafL _ _ _(capped_prices_sound F)Node)Yaf5 _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->Yb0 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End Qdqr.
Module Qdqs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QdKZ QdKY QcL Qc6.
Import panProps.
Import QdbO Qdqn Qdqo Qdqp QbY.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yeh C(set_var key v s)q n) ->Yeh C s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yeh C s p a ->Yeh C s(Seq p(panLang.Return e)) (1+(a+YF(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YF(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YF(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YF(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIq Qdqr.
Definition witness_rate:N:=4800000000000.
Definition body_allowance C:=YF witness_scan+23*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbA hp fp sp ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=87400000000000/\ 4800000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yeh C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yeh _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybv(n2w 0) /\ Ya entry YeK(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Yv7 s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[chain_work]in L;change(pending 1)with 875 in L;nia.
- exact(fun R=>proj2(YeC witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YF ?p] =>let x:=eval vm_compute in(YF p)in change(YF p)with x end;lia.
Qed.
End Qdqs.
Module Qdqt.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcH Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcj Qas QcL Qdqs QcN QcO Qdq.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ybn _ _ _(Yae _ _ Ygi YcE)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:Y7 u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End Qdqt.
Module Qdqu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QfC QbQ QcL.
Import panProps.
Import QbY QfM QdIq Qdqs.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import Qdqt QcN QcO QJ QG.
Definition YlcZ:N:=Eval vm_compute in body_allowance witness_rate+100.
Definition from_base:N:=Eval vm_compute in(YlcZ+6170446031349).
Definition decode_base:N:=(YlcZ+6170446031243).
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",(YlcZ+54));(strlit "_decode_witness_node_mpt",(YlcZ+21)); (core_name,(YlcZ+0))].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>Ycu witness_rate QG.entry_call(set_clock k s0) (Ybu funded_prices)).
Proof.
refine(Ybn _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(YkVO witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply YdP;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Yz8.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End Qdqu.
Module Qdqv.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QcH Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qcj Qas QcL Qdqs QcN QcO Qdq.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdqu QBd QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->Yeh C s mpt_in from_base).
Proof.
intro Big;refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:Y7 u).
{ refine(Yld mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices _ _ _ _ from_base witness_decl eq_refl u Site Mu H)as Pay.
intros r t j E Nt W;destruct(Pay _ _ _ E Nt W)as(L&G).
split;[|exact G].
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End Qdqv.
Module Qdqw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Qaa Q8U.
Import Ast.
Import Parameters.
Import QbB QfC Qa1J Qbu Qap QaA Qbe QbQ QcL.
Import panProps.
Import QbY QdIq QdKf QdZt.
Import QdB QcT Qbu QdZu.
  Section Upto.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition upto s p n:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k<=n.
Lemma Ylca s p n:@Yb9 F YF p n ->mapped s ->upto s p n.
Proof. intros B M r t k E Nt W;exact(B s r t k M E Nt W). Qed.
Lemma Ylcb s key sh e q n:(forall v,eval s e=Some v ->upto(set_var key v s)q n) ->upto s(Dec key sh e q)(YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
destruct(bool_decide _);[|injection W as<-;lia].
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J)as P.
change(YF(Dec key sh e q)+j<=YF(Dec key sh e q)+n);lia.
Qed.
Lemma Ylcc s p q a b:upto s p a ->(forall u,evaluate(p,s)=(None,u) ->upto u q b) ->upto s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J)as X;injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J)as X;pose proof(Q u eq_refl _ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
  Definition Ylcd f:exp 64:=RField 2(Var Local(strlit f)).
Definition length_ok f cap s:=forall n,eval s(Ylcd f)=Some(ValWord n) ->w2n n<=cap.
Definition Ylce f cap args:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w cap))(Ylcd f))(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip.
Definition length_loop f p:prog 64:=While(Cmp asm.Lower(Var Local(strlit "i"))(Ylcd f))p.
Lemma Ylcf f cap s t:FLOOKUP(locals t)(strlit f)=FLOOKUP(locals s)(strlit f) ->length_ok f cap s ->length_ok f cap t.
Proof. intros Same Ok n E;apply Ok;unfold Ylcd in*;cbn[eval]in*;rewrite Same in E;exact E. Qed.
Lemma YkX3 f cap args s t:cap<dimword 64 ->mapped s ->evaluate(Ylce f cap args,s)=(None,t) ->t=s/\length_ok f cap s.
Proof.
intros Small M E;pose proof(Q0y.YIu _ _ s t(proj1 M)E)as ->;split;[reflexivity|].
destruct(eval s(Cmp asm.Lower(panLang.Const(n2w cap))(Ylcd f)))as[[[w]| |]|]eqn:G;try solve[unfold Ylce in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;discriminate E].
destruct(classical_dec(w=n2w 0))as[->|Ne];[|destruct(QamU.Ydlg _ args s s w(proj1 M)G Ne E)].
destruct(QHq.YeT0 s _ _ G)as(x&y&X&Y&Le).
cbn[eval]in X;injection X as<-;intros n N;rewrite N in Y;injection Y as<-.
rewrite w2n_n2w,N.mod_small in Le by exact Small;exact Le.
Qed.
Lemma Ylcg f p cap s:nested_stride(strlit "i")p=Some 1 ->keeps_local(strlit f)p=true ->body_without_continue p=true -> @Yb9 F YF p 150 ->cap<dimword 64 ->mapped s ->Ya s(strlit "i")(n2w 0) ->length_ok f cap s ->upto s(length_loop f p)(YF(length_loop f p)+(YF(length_loop f p)+150)*cap).
Proof.
intros St Keep No Cost Small M I Ok r t k E Nt W.
refine(YnU YF _ p(fun u n=>mapped u/\length_ok f cap u/\exists i,Ya u(strlit "i")i/\w2n i<=cap/\n=cap-w2n i)150 _ _ _ _ _(conj M(conj Ok(ex_intro _(n2w 0)(conj I(conj(N.le_0_l _)(eq_sym(N.sub_0_r cap)))))))E Nt _ W).
intros z n v res u(Mz&Okz&i&Iz&Le& ->)G Nz _ B Good.
destruct(QxJ.lower_true z _ _ v G Nz)as(x&y&X&Y&Lt).
pose proof(eq_trans(eq_sym X)Iz)as Xi;injection Xi as ->.
pose proof(Okz y Y)as Cap.
split;[intros j J;exact(Cost(dec_clock z)res u j Mz B Good J)|].
destruct res as[a|];[destruct a;try lia;exfalso;exact(YaHv _ No _ _ B)|].
pose proof(YhZ(strlit "i")p 1 St(dec_clock z)i Iz)as Next;rewrite B in Next.
pose proof(YeJ(strlit f)(p,dec_clock z)Keep None u B(or_introl eq_refl))as Same.
assert(Up:w2n(i+n2w 1)%w=w2n i+1)by(rewrite Yo by lia;reflexivity).
exists(cap-w2n(i+n2w 1)%w);split;[lia|split;[exact(YI _ _ _ _ B Mz)|split;[exact(Ylcf f cap(dec_clock z)u Same Okz)|]]].
exists(i+n2w 1)%w;split;[exact Next|split;[lia|reflexivity]].
Qed.
End Upto.
  Definition starts f(p:prog 64):bool:=match p with Seq(If(Cmp asm.Lower _(RField _(Var Local v)))_ _)_=>bool_decide(v=strlit f)|_=>false end.
Definition Ylch a b(p:prog 64):option N:=if starts "f0" p then a else if starts "f1" p then b else None.
Definition part f:prog 64:=match QmH.marked_regions(fun p=>if starts f p then Some 0 else None)leaf_body with(p,_)::_=>p|_=>panLang.Skip end.
Definition Ylci(p:prog 64):prog 64:=match p with Seq _ q|Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition nonce_rest:=Eval vm_compute in Ylci(Ylci(Ylci(Ylci(part "f0")))).
Definition balance_rest:=Eval vm_compute in Ylci(Ylci(Ylci(Ylci(part "f1")))).
Definition Ylcj:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[Var Local(strlit "acct_out");panLang.Const(n2w 8)];panLang.Const(n2w 32)].
Definition restart:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Example Y75:part "f0"=Seq(Ylce "f0" 8[panLang.Const(n2w 21)])(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))).
Proof. vm_compute;reflexivity. Qed.
Example balance_shape:part "f1"=Seq(Ylce "f1" 32[panLang.Const(n2w 22)])(Seq Ylcj(Seq restart(Seq(length_loop "f1" Ykdk)balance_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition quote:=Ydr(YaN capped_prices).
Definition worth o:N:=match o with Some n=>n|None=>0 end.
Definition plain p:N:=worth(quote p).
Definition Ylck f p cap:=YF(length_loop f p)+(YF(length_loop f p)+150)*cap.
Definition Ylcl:N:=Eval vm_compute in 1+(plain(Ylce "f1" 32[panLang.Const(n2w 22)])+(1+(plain Ylcj+(1+(plain restart+(1+(Ylck "f1" Ykdk 32+plain balance_rest))))))).
Definition no_loops(_:exp 64)(_:prog 64):option N:=None.
Definition nonce_tail:N:=Eval vm_compute in worth(QmH.region_quote(Ylch None(Some Ylcl))no_loops(YaN capped_prices)nonce_rest).
Definition Ylcm:N:=Eval vm_compute in 1+(plain(Ylce "f0" 8[panLang.Const(n2w 21)])+(YF(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YF(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(Ylck "f0" nonce_step 8+nonce_tail))))).
Definition Ylcn:N:=Eval vm_compute in worth(QmH.region_quote(Ylch(Some Ylcm)None)no_loops(YaN capped_prices)leaf_body).
Print Ylcn.
Lemma quoted {F}p n:quote p=Some n ->@Yb9 F YF p n.
Proof. exact(YeF _(capped_prices_sound F)p n). Qed.
Lemma Ylco:Ylcl=1+(plain(Ylce "f1" 32[panLang.Const(n2w 22)])+(1+(plain Ylcj+(1+(plain restart+(1+(Ylck "f1" Ykdk 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl Ylcl). Qed.
Lemma Ylcp:Ylcm=1+(plain(Ylce "f0" 8[panLang.Const(n2w 21)])+(YF(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YF(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(Ylck "f0" nonce_step 8+nonce_tail))))).
Proof. vm_cast_no_check(eq_refl Ylcm). Qed.
Lemma YNA p:quote p<>None ->quote p=Some(plain p).
Proof. unfold plain;destruct(quote p);[reflexivity|contradiction]. Qed.
Local Opaque quote plain.
Theorem Ylcq {F}:@Yb9 F YF(part "f1")Ylcl.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite Ylco;fold(upto s(Seq(Ylce "f1" 32[panLang.Const(n2w 22)])(Seq Ylcj(Seq restart(Seq(length_loop "f1" Ykdk)balance_rest))))(1+(plain(Ylce "f1" 32[panLang.Const(n2w 22)])+(1+(plain Ylcj+(1+(plain restart+(1+(Ylck "f1" Ykdk 32+plain balance_rest))))))))).
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact M]|intros u E;destruct(YkX3 "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact M]|intros u Z].
pose proof(YI _ _ _ _ Z M)as Mu.
pose proof(Ylcf "f1" 32 s u(YeJ(strlit "f1")(Ylcj,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcZ _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply Ylcc.
- refine(Ylcg "f1" Ykdk 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(Ylcf "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact(YI _ _ _ _ L Mu)].
Qed.
Definition always {F}(_:prog 64)(_:state 64 F):Prop:=True.
Lemma Ylcr {F}a b p n:(forall q m,List.In(q,m)(QmH.marked_regions(Ylch a b)p) ->@Yb9 F YF q m) -> @QJ.context_checks F always(fun _=>true)no_loops p ->QmH.region_quote(Ylch a b)no_loops(YaN capped_prices)p=Some n ->@Yb9 F YF p n.
Proof.
intros Parts Checks Q s r t k M E Nt W.
refine(QmH.Y4f(Ylch a b)no_loops(YaN capped_prices)always(fun _=>true)(fun _ _ _ _ _ _ _ _=>Logic.I)_ p n _ Checks Q s r t k Logic.I M E Nt W).
- intros f ps q sh m D L z ? ? ? _ Mz;exact(capped_prices_sound F f ps q sh m D L z _ _ _ Mz).
- apply QmH.YSN;intros q m In z ? ? ? _ Mz;exact(Parts q m In z _ _ _ Mz).
Qed.
Lemma Ylcs {F}:@Yb9 F YF nonce_rest nonce_tail.
Proof.
refine(Ylcr None(Some Ylcl)nonce_rest nonce_tail _ _ _).
- assert(R:QmH.marked_regions(Ylch None(Some Ylcl))nonce_rest=[(part "f1",Ylcl)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact Ylcq.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem nonce_part {F}:@Yb9 F YF(part "f0")Ylcm.
Proof.
intros s r t k M;revert r t k;rewrite Y75.
rewrite Ylcp;refine(_:upto s _ _).
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact M]|intros u E;destruct(YkX3 "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply Ylcb;intros v V;cbn[eval]in V;injection V as<-.
apply Ylcb;intros v V;cbn[eval]in V;injection V as<-.
apply Ylcc.
- refine(Ylcg "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(Ylcf "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply Ylca;[exact Ylcs|exact(YI _ _ _ _ L M)].
Qed.
Theorem Ylct {F}:@Yb9 F YF leaf_body Ylcn.
Proof.
refine(Ylcr(Some Ylcm)None leaf_body Ylcn _ _ _).
- assert(R:QmH.marked_regions(Ylch(Some Ylcm)None)leaf_body=[(part "f0",Ylcm)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact nonce_part.
- unfold leaf_body;cbn;repeat split;try(intros extra Bad;discriminate Bad).
- vm_compute;reflexivity.
Qed.
End Qdqw.
Module Qdqx.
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
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcO Qgr Qdq QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QyA QJ QdZu Qdqw.
  Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QdZu QBM Qdq QfV QyA.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylcu:=(strlit "ws_account_leaf",QdZU.leaf_steps)::root_layers.
Lemma Ylcv:Y2Z Ylcu.
Proof.
assert(D:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
refine(YRa _ _ _ _ _ _ root_layers_covered D _).
refine(Ybn _ _ _ YcE);intros input ctxt s0 k _;apply YdP;apply QdZU.YlEM.
Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",Ylcn)::Ylcu.
Definition price_of m p:=match YmK(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:Y2Z refreshed.
Proof.
apply Ykb8;[|vm_compute;reflexivity].
refine(YRa _ _ _ _ _ _ Ylcv account_decl _).
refine(Ybn _ _ _ YcE);intros input ctxt s0 k _;apply YdP;exact Ylct.
Qed.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y2Z cached.
Proof.
refine(Ykb8 refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Print cache_cost.
Print optional_cost.
Print root_cost.
End Qdqx.
Module Qdqy.
Import QnC Qaex.
Import QahF Qafb Qaff.
Import QafH Qg1 Qmo QafI Qafa.
Import Qaey SiteTracker QT Qab QQ Qaw Qah.
Import QcN QzR QcO Qqm Qbr QaX Qgp Qa5 QaR Qcw QG QN Qao QaI QJ.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.
Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QahF QC5.
Import Qaqo QafI Qer QfP Qa3 QaI.
Import QT QN QQ Qah Qaw Qas Qa5 QaMx QJ QG Qg1 Qmo.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QEb.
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
Import QT QN Qbb Qas QQ.
Import alist.
Import QJ Qf1 Qiz QQ QaA QmQ QbY Qa6Q Qlx QG QcN QcO Qgr QdK8 QdKD QnC Qfc Qaw Qah.
Import panSem.
Import QN QQ QT Qlx QJ Qiz Qa7e QG QaN.
Import Qaev QnC Qa8P QqX Qas.
Import panProps.
Import Qao Qbb Qlx Qi8 Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal QnC.
Import Qas QyA QdKD Qa8P Qaex Qaev Qaey QqX Qa6Q QfC.
Import QlF QmH QdqU QdqR.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y7 st) /\ YdOM QG.entry_call start/\YbI5 QG.entry_call start/\YbFk QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YkKl)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(Ydwf input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdPk(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdQU input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdPh start M B Sites)as Fill;pose proof(YdON QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdOL start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YDL with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YDL=Seq(While Yi4 Yiw)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid/\ heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid/\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid/\ heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid/\tail_price=1+(4+(tail_price-5)) /\0<fill_paid/\0<rlp_paid/\0<hash_paid/\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YDL,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
rewrite D in Df;injection Df as _ ->_;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Ybn _ _ _(Yae _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YDL tail_price).
{ intros s R M;destruct(YdO4 start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb1Z P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End Qdqy.
Module Qdqz.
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
Import QN QT QQ QaP Qad QJ QG QaT Qke QbX Qcj Qas QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QlF QdqR Qad Qes.
Definition cap_mark(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Theorem cap_arenas {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YHI u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(Yld cap_mark start u YHI lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma cap_space {F}(s:state 64 F):Y7 s ->QdqR.room s<=251658241+depth.
Proof.
intros(hp&fp&sp& (Ph&_) &Low&High&_).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold QdqR.room,lift,Yru;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End Qdqz.
Module Qdr0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN.
Open Scope N_scope.
Import Qb5.
Import Ast.
Import Qv2.
Local Opaque Yi.
Import QJ QdqR.
Lemma Ylcw C available {F} p q(s:state 64 F)a b:room s<=available ->pays C s p a -> (forall u,evaluate(p,s)=(None,u) ->Ybr u q(b+C*room u)) ->Ybr s(Seq p q) (1+((a+C*available)+b)).
Proof.
intros Init left right r t k E good W;pose proof(N.mul_le_mono_l _ _ C Init)as Room;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+((a+C*available)+b));lia.
- destruct(YaD YF q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J)as Cost;cbn[QdqR.left]in Cost;pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+((a+C*available)+b));lia.
Qed.
End Qdr0.
Module Qdr1.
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
Import QU QT Qb5 QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ QiW Qyf Qb5 QlF QJ Qe3 QhC QaR Qo8 QdqR Qdr0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdqg.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=YU0(count_word "sw") (YU0 zero(1+((scan_cost(below(strlit "i") (var "cap"))Ytg r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y2c root start L.
Hypothesis Env:Yik root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YHI s ->room s<=available.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start Ytg r1 ->Yb0 root start YEc r3 ->Yb0 root start account_row r4 ->Yb0 root start YQb e ->Yb0 root start YHI(heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybr s YHI(heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSl root start);[exact R|];intros v V R1.
pose proof(YJY _ _ _ _ _ Tab Slot V)as ->.
apply(YSl root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YMd;[discriminate|apply YAt]).
rewrite E2 in R2|-*.
apply(Ylcw C available);[exact Initial| |].
{ refine(counted_pays C root start s2(strlit "i")(var "cap")Ytg pos r1 L _ small _ _ _ Row1 _ M(YAt _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YXu "cap" Ytg pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkKp(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
match goal with|- Ybr _ _(?d+(w+?h)+C*room s3) =>replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YkKq;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(pays_work C _ _ _(Wit _ Rb M3)a b c). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YMd;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc2J;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YEc YkKv pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(YXu "cap" YEc pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YAt|apply YMd;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSl root start);[exact R6|];intros av AV R7.
pose proof(YJY _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc2J;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YQb apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(YXu "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YAt|apply YMd;[discriminate|apply YAt]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End Qdr1.
Module Qdr2.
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
Import QT Qap QQ QN QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ QlF QJ Qe3 Qap QhC QaR QmH Qo8 QdqR Qdqg QcL Qdqv Qdqu QBd QDX Qdqj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qdqk Qdr1.
Definition fee b:=YF funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y2c root start L.
Hypothesis Env:Yik root start callee.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YxX _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Definition low_root_calc available L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkKz) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)Ytg) (fun r1=>bind(region_quote no_marks no_loops callee YEc) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YQb) (fun e=>region_quote(mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:Y2c root start L.
Hypothesis Env:Yik root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YHI s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee from_base=Some n ->Yb0 root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YQL root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YWX(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start Ytg r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C from_base available small Counts Fund Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YQL root start _ _ replay n Env _ Q);apply YSN;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qdr2.
Module Qdr3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import Qb2 QT Qai QJ QY QN QG.
Import words.
Import QG Qai5 Qa8 Qag QQ QJ QN QT QU Qbs QaI Qai QY Qgj QaX Qae Qad Qac Qah QaT QaK Qaw QZ QgU QaJ QbX Qb2 Qab Qau Qfq QaE Qd0 Qa7 QbJ Qr3 Qfp Qfx Qao.
Import QbK Qet.
Import option.
Import QbY QaP QavT Qat QtL Qazl Qazm.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO QaYK Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qnm Qh8.
Import QaJ QN1 QKQ Qat QZ QQm QaE Qau Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import QaJ QN1 Qb0z QZ QaK QQ QaI Qfx Qac QJ Qab Qfp QY QN Qae Qbs.
Import Base.
Import Qaw Qat QZ QaN Qfx Qfp Qau Qad QU Qbs QhK QcYT QcYU QT Qah QbK QQ QaI Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Q8L Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 QaL Qcfb Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 QcY8 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QaE.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qkh Qg1 Qhf Qpc QdL Qb6.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import QcH Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV QbK Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qaw Qke QBE Qsu Qag Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG Qb2 QaI QT QU Qao QN QQ QaK QZ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qet QRx QvN.
Import Qad Qae Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV Qb6 QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR Qto QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import QaL Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp QcH Qhi Qhl Qj0 QBb Qah Qaw Qfp QTO Qf1 QbJ QqB Qha Qd0 Qa7 Qeg.
Import QcZN Qbsb.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT QdL Qj6 Qdu QpX QRT QyY QaE Qat QaK Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ QZ Qfx QaI QJ Qa5 QaR Qab QU.
Import Qao FrameIterationWork.
Import QY Qer Qag Qcw Qkc QcF Qbs Qae Qad QbK Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qyp Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qgj QgU QbX Qb2 Qd0 Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QMK QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qnm Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq Qv6.
Import Qkz.
Import QvH QDr QLG QaE QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau Qa8 QEc QaK.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel QGO.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP Qto QRs QiV QaL.
Import Qeg.
Import QcH Qb6 Qaw.
Import Q73 Qae QbRb Qac Qah Qag QU.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada QbK Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao Qad QtQ.
Import QZ Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG QkH.
Import Qag Qjd Qjt QoS Qng Qo6 QbK QbO QnL QjS Qob Qoj QqA Qht QaJ QaE QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY Qjv QkI QZ Qab Qac QgA QfJ QmF Qae QgG Qa3 QpW Qbr QaR Qkn Qa8 Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qg1 Qsd QdL Qb6 Qhf Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QaL QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN QAM Qgw QcF Q6D Q8A.
Import Qc3f QH3 Qpl QtM QcHx QXx QcI0 QcI4 Q7H Q2M Qc3e QkH QiG Q6c QUK.
Import Qcpo Qsf QciA QcqX.
Import Qcpa Qcpb.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qgj QaX QgU Qb2 Qfq Qd0 Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qnm Qh8.
Import Qah Qaw.
Import QYx QY3.
Import QZk.
Import QOS QZu QZJ Qac QaJ Qdr Qab QaP QT Qag QU QQ QJ QN QEx Qau QaK Qiq QaE QZ Qat QG QY Qae Qai QaT QHw Qa8 Qad QDo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI.
Import Qrv Q9h Q63 Qh6 QSE QbX QfD QKZ Qcph QXm QPS QcqA Qtm Q9R.
Import QQ1 QcqF QaE QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaJ QbX QZ Qae Qad QiG.
Import Q0r Qcq8 Qa8 QaX.
Import QaZU QaY7.
Import QQ1.
Import Qgj.
Import QZ Qa7.
Import QcK QaP QU Qah QEx QY Qc4 Qke Qpc Qdr QqC QJ QaJ Qab QQ QG QN QT Qac Qad QaT QaL QcvF QcvH QctR QGd Q63 Q2M Qau Qae QdDw Qc3X Q6D Qp8 QaE QKZ QcqA QPS Qcq9 QcU QdE2 QcvA QcvL QcvM QdDg QdDh QdDi QdDs.
Import QiG Qb2 QfA ProtectedGlobal.
Import SiteTracker Q9R Qrv QXm.
Import QUF QSV QzZ Qtm Qh6 QdDx QdDc QdE3 Qai Qaw QdL QaN QsB Qanp Qao0 Qans Qanq Qanr Qanv Qhf Qanu QaK QdDv QdDz QdE0 QdE4 QdE5 QdDy Qag QdES QdEo QdEm QdFk.
Import QdFo QdIP QlF QdIQ QVH QdBm Qaqk Qpc Qau QaL QHw QanU Qaoq Qaqe Qanu QaoU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition table_limit:=4194301.
Example table_limit_checked:YCl 20=table_limit.
Proof. vm_compute;reflexivity. Qed.
Lemma capacity_mono stride:20<=stride ->YCl stride<=table_limit.
Proof.
intros W;rewrite<-table_limit_checked;unfold YCl.
apply N.sub_le_mono_r,N.div_le_compat_l;lia.
Qed.
  Import Qv6 Qd0.
Definition Ylcx:N:=2097150.
Lemma instance_limit {F}(s:state 64 F)hp r:mapped s ->Ybj s hp r ->exists pos,Yao s(Yq r)24 pos/\w2n pos<=Ylcx.
Proof.
intros M R.
destruct R as(_&Key&_&_&_&_&_&_&pos&next&live&slots&Lay&_&_&Bal&Bound&_).
pose proof(Yatl _ _ _ _ _ _ _ _ _ M Lay)as(Cap&_).
pose proof(proj1(proj2(proj2(proj2(proj2 Lay)))))as Wide.
assert(W:20<=table_stride r).
{ unfold Ylf in Key;lia. }
pose proof(capacity_mono(table_stride r)W)as Width.
exists pos;split;[apply Lay|].
unfold Yuu in Bal;unfold Ylcx,table_limit in*.
destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z|];lia.
Qed.
Lemma instance_room {F}(s:state 64 F)hp r:Ybj s hp r ->w2n(Yq r)+88<=w2n hp.
Proof. intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);unfold Yc9 in*;lia. Qed.
Section Replay.
Context {F:Type}.
  Theorem replay_is_quiet(start en:state 64 F)cache upper bs storage ws lo hi:mapped start ->base_addr start=n2w 2701131776 ->(forall key,List.In key YAP ->Yil start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Yg3 start ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ya en(strlit "out")upper ->YPA en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y4T start en upper ws lo hi bs storage ->YkLT en upper hi.
Proof.
intros M B Constants P Pw Sites En H Al Cap External Placed Gap(_&Low&Sp&Hi&Older&Ws&Layout&Bs&BsFit& (top&row&Hp&Slot&Row&Size) &Sw&Ready&Width&Floor).
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
intros q caller D E Path.
destruct(YdwS start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P Pw En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path)as(r&_&_&Q).
exact Q.
Qed.
End Replay.
Example YRA:keeps_key(strlit "bs")Ydu list_site=true/\keeps_key(strlit "ws")Ydu YaO=true/\ keeps_key(strlit "bs")Ydu YaO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem root_counts_at_entry input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yjxr start(1+1) ->Yg3 start -> (forall b,reached QG.entry_call start YaO b ->YlG YaO b(Yjb start)Y8b) ->forall en,reached QG.entry_call start replay en ->1<=clock en ->Y2c replay en Ylcx.
Proof.
intros D start Arch Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
destruct(Ygb start M Base(Ygc _(proj1 M)Pairs))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Men.
  destruct(YdrO start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(YdrK e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaO b site caller)by exact(ProofBatch0064.Qamo.lreach_compose _ _ _ _ _ _(YBN _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(YuB list_mark(strlit "compute_state_root")YaO list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YBN _ _ _ _ _ PathY)as Lb.
pose proof(reached_trans _ _ _ _ _ _ Rb(Yaa _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(Yay _ _ _ _(Yaa _ _ _ _ Ly));lia).
  destruct(Ydwb input ctxt s0 k en D Re U P Frames)as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9& (hc&row&Hc&Slot72&Row&Size) &Sw&Ready&Width&Floor).
assert(hc=cache)by(unfold Yn in Hc,H;rewrite Hc in H;injection H as X;exact X);subst hc.
destruct location_keys_checked as(_&_&CBs&_).
assert(BsY:FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-Bs,Een;change(FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals caller)(strlit "bs"));symmetry.
exact(proj2(Yaj _ _ CBs _ _ _ _(proj1 My)(proj1 YRA)(Yaa _ _ _ _ Ly))). }
  assert(WsBs:w2n ws+8<=w2n bs).
{ destruct(Yk3k input ctxt s0 k b sys 0 D U P Rb Rs ltac:(lia))as(w0&b0&lo0&hi0&Ws0&Bs0&Room&_).
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yaj _ _ QdFk.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YRA))(Yaa _ _ _ _ L))). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yaj _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YRA))(Yaa _ _ _ _ L))). }
rewrite Ws,Ws0 in E1;injection E1 as ->;rewrite Bs,Bs0 in E2;injection E2 as ->;lia. }
  destruct(YuB YdrI(strlit "compute_state_root")list_site YdrJ y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(reached_trans _ _ _ _ _ _ Ry(Yaa _ _ _ _(YBN _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
assert(Entered:exists ll lt,QJ.entry_call y(strlit "build_block_access_list_rlp")[]listbody ll lt).
{ destruct YkAY as(kk&sh&q&Es&_).
destruct(QdDc.lreach_first _ _ _ _ Ly)as[(E&_)|(r&u&Step&_)].
- rewrite E,Es in Here;destruct Here as(Bad&_);discriminate Bad.
- rewrite Es in Step;inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 _ _ _];subst.
exists ll,lt.
pose proof(QdEo.YZO y _[]bd ll lt listbody My Enter1 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
exact Enter1. }
destruct Entered as(ll&lt&Eq0).
pose proof(YbI _ _ _ _ _ _ _ _ _ Ry YkAZ Eq0)as Rl.
destruct(Arch y[]ll lt bs Rl Eq0 Ty BsY)as(bo&arr&pl&rows&n&cell&Cat&Room&Reads).
pose proof Cat as(_& (idx&hj&key&log&owner&tab&Hj&_&Jy&_&_&_&LogBo&BoArr&_) &_).
set(low:=n2w(w2n log+YP):word 64).
assert(Lw:w2n low=w2n log+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Yjxp y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as Band.
destruct(YkLO y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as(hp&st&ac&Hy&Ty0&Rst&Rac).
set(J:=spared y bs low arr)in*.
set(P0:=fun s:S=>YkLK s hp bs st ac J).
assert(Frame:forall s t:S,Yl t=Yl s ->P0 s ->P0 t)by(intros s t E;exact(YkLM s t hp bs st ac J E)).
assert(Calls:YlG list_site y P0 YkAX).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkAX in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkAa y q u xs Lq Hq)as(-> & -> & ->).
assert(Own1:P0 y)by exact(Frame(Yl y)y eq_refl Own).
apply(Frame z(Yl z)eq_refl).
pose proof(QdEo.YZO y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl1.
exact(YkLR start y z ls1 r bo arr pl rows n bs cell low hp st ac M Base Rl1 Body Cat Band Hy Rst Rac Own1).
- exact(YdrD list_site y P0 _ q u _ xs body ls1 rt1(proj1 My) (Ydra list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yl before)before eq_refl).
refine(YdrF list_site y P0(fun _=>false)YdrI YkAX _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yl y)eq_refl Ty0). }
rewrite Phrase in End.
destruct(YdrN before caller site args replay ls rt Mbefore End Here Enter)as(upper0&Hp&_&Out0&Heap&Mem&Dom&Byte&Glob&Grow&Cap).
rewrite<-Een in Out0,Heap,Mem,Dom,Byte,Glob.
unfold Ya in Out0,Out;rewrite Out in Out0;injection Out0 as<-.
pose proof Before as((h1&Hh1&Lh1&Lim1) &_).
assert(h1=upper)by(unfold Yn in Hp;rewrite Hh1 in Hp;injection Hp as X;exact X);subst h1.
assert(NotHeap:strlit "bs"<>strlit "heap_ptr")by discriminate.
assert(Ten:YkLK en hp bs st ac J).
{ refine(YkLL before en hp bs st ac J J Dom Byte _(Glob(strlit "bs")NotHeap)_ _ _ _ Before).
- exists(Yac upper(n2w 32));split;[exact Heap|specialize(Grow Lim1);lia].
- intros;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros x Jx;split;[intros ? ? ? _ _;now rewrite Mem|exact Jx]. }
destruct Ten as(_&_&Bs88&Ss&Sa&Os&Oa&Rds&Rda&Values).
assert(Same:Yq st=Yq storage).
{ destruct Ss as(_&A),Sw as(_&B0);unfold Yj in A,B0;rewrite A in B0;injection B0 as X;exact X. }
rewrite Same in Values.
assert(Counted:forall r,w2n bs+80<=w2n(Yq r) ->Ybj en hp r ->YkLS en upper hi Ylcx(Yq r)).
{ intros r Above Rr;split;[lia|split;[pose proof(instance_room en hp r Rr);lia|exact(instance_limit en hp r Men Rr)]]. }
refine(YkLf en cache upper hi row storage bs(Yq ac)Ylcx Men H Al Lim(proj1 Row)Bs Slot72 F9 ltac:(lia)Sw Ready Sa(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YZA input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout)Floor _ _ _).
- rewrite<-Same;exact(Counted st Os Rds).
- exact(Counted ac Oa Rda).
- refine(YkLH en _ _ _ _ Values);intros v(x& <- &Above&Rx&_);exact(Counted x Above Rx).
Qed.
End Qdr3.
Module Qdr4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QU QN.
Import Ast.
Import QT Qdc Qa3D.
Import list.
Import Qa6H QaR QQ Qap QaA.
Import finite_map.
Import QN QT QU Qb5 QQ QJ Qap Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import Qyf Qh9 Qbe QdIt QbY QaA.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdIu.
Theorem Ylcy {F} bound(s:state 64 F)al bl:mapped s ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->w2n al<=bound ->Qb5.Ybr s(Yh guestFn_common_prefix_length) (YkOe bound).
Proof.
intros M Al Bl Small;rewrite YkOd.
assert(Bound:Qb5.Ybr s(DecCall(strlit "n")One(strlit "min") [Var Local(strlit "al");Var Local(strlit "bl")] (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While Yb0l Yb0m) (panLang.Return(Var Local(strlit "n")))))) (YF(Yh guestFn_common_prefix_length)
+(9+((1+operand_steps(panLang.Const(n2w 0:word 64)))+(1+((4+(4+prefix_round)*bound)+(1+operand_steps(Var Local(strlit "n"):exp 64)))))))).
{ apply(YkOb(strlit "n")One(strlit "min")_ _ _ _ s[ValWord al;ValWord bl]);[cbn[extra.OPT_MMAP eval];rewrite Al,Bl;reflexivity|].
intros p ls rt Look;unfold lookup_code in Look;rewrite(proj1 M),Yb0q in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split.
- intros r t k E NT W;exact(YeF(F:=F)(fun _=>None)ltac:(intros f ps p sh n _ Q;discriminate Q)_ _ YkOc _ r t k(M:mapped(set_locals _(dec_clock s)))E NT W).
- intros v u Run;lazymatch type of Run with evaluate(_,?en)=_=>assert(En:Ya en(strlit "a")al/\Ya en(strlit "b")bl)by(split;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)end.
pose proof(eq_trans(eq_sym Run)(YadN _ al bl(proj1 En)(proj2 En)))as Same;injection Same as -> ->.
apply YaPd;intros z[= <-]_.
apply YyC.
+apply(prefix_scan_work bound _(YTc true al bl)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*unfold YTc;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
+intros w _ r t k _ _ W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. }
intros r t k E NT W;refine(N.le_trans _ _ _(Bound r t k E NT W)_);unfold YkOe.
assert(A1:YF(Yh guestFn_common_prefix_length)<=10)by(vm_compute;discriminate).
assert(A2:operand_steps(panLang.Const(n2w 0:word 64))<=3)by(vm_compute;discriminate).
assert(A3:operand_steps(Var Local(strlit "n"):exp 64)<=3)by(vm_compute;discriminate).
set(x:=(4+prefix_round)*bound);lia.
Qed.
End Qdr4.
Module Qdr5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR QQ Qap QaA.
Import finite_map.
Import QN QT QmA QQ QJ Qap Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY QbQ Qbe.
Local Opaque source_work.
Section Charge.
Context {F:Type}.
Definition bill(s:state 64 F)p:=match source_work YF p s with Some n=>n|None=>0 end.
Lemma billed s p:source_work YF p s=Some(bill s p).
Proof. unfold bill;destruct(YaD YF p s)as[k ->];reflexivity. Qed.
Lemma Ylcz s a b t:evaluate(a,s)=(None,t)->bill s(Seq a b)=1+(bill s a+bill t b).
Proof.
intro E;pose proof(billed s(Seq a b))as W;rewrite YaW in W;cbn[work_layer]in W;rewrite E,<-!YaW,(billed s a),(billed t b)in W;now injection W.
Qed.
Lemma Yld0 s x sh e p v:eval s e=Some v ->bill s(Dec x sh e p)<=YF(Dec x sh e p)+bill(set_var x v s)p.
Proof.
intro E;pose proof(billed s(Dec x sh e p))as W;rewrite YaW in W;cbn[work_layer]in W;rewrite E,<-YaW,billed in W.
unfold set_var,set_locals in*;destruct(bool_decide _)in W;injection W as<-;lia.
Qed.
Lemma Yld1 s e a b w:eval s e=Some(ValWord w) ->bill s(If e a b)=YF(If e a b)+bill s(if negb(bool_decide(w=n2w 0))then a else b).
Proof.
intro E;pose proof(billed s(If e a b))as W;rewrite YaW in W;cbn[work_layer]in W;rewrite E in W.
cbn[ValWord]in W;destruct(negb(bool_decide(w=n2w 0)))in W|-*;rewrite<-YaW,billed in W;injection W as<-;reflexivity.
Qed.
Lemma Yld2 s k sh f args q vs pc ls rt v z:extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->bill s(DecCall k sh f args q)<=YF(DecCall k sh f args q)+ (bill(set_locals ls(dec_clock s))pc+bill(set_var k v(set_locals(locals s)z))q).
Proof.
intros A L R;pose proof(billed s(DecCall k sh f args q))as W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W;rewrite A,L in W.
destruct(clock s=?0)in W;[injection W as<-;lia|].
rewrite R,!billed in W;destruct(andb _ _)in W;injection W as<-;lia.
Qed.
Lemma Yld3(root:prog 64)(start:state 64 F):forall p,reached_loops root start(fun _ _=>None)p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[apply IH|split;apply IH|intros ? Bad;discriminate Bad].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
Qed.
Lemma Yld4 s p t n:mapped s ->evaluate(p,s)=(None,t) ->normal_quote_using(fun _ _=>None)(YaN Yb0P)p=Some n ->bill s p<=n.
Proof.
intros M E Q;refine(YVI p s(fun _ _=>None)_(Yb0V p s)p n _ Q s None t _(reached_root _ _)M E ltac:(discriminate)(billed _ _)).
apply Yld3.
Qed.
End Charge.
End Qdr5.
Module Qdr6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QaB QJ QU Qnt QN.
Import Ast.
Import QT Qa3D.
Import list.
Import Qa6I Qgn Qa6J QaR Qbc Qa6K Qsy QQ Qa6O QaA.
Import finite_map.
Import QN QT Qa6K QU QQ QJ Qgn Qa6J QaB Qnt Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY Qdr4 QdK5.
Local Opaque source_work.
Import Qdr5.
Lemma Yld5 {F}(s u:state 64 F)pc ls rt val seg key level klen:mapped s ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")(n2w 0) ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->QJ.entry_call s(strlit "common_prefix_length")Yb0s pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->bill(set_locals ls(dec_clock s))pc<=40.
Proof.
intros M Seg Sl Key Level Len(vs&Args&L&Clock)Run.
unfold Yb0s in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord(n2w 0);ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),prefix_decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(Ylcy 0 en(n2w 0)(klen-level)%w M _ _(N.le_refl _)_ _ _ Run ltac:(discriminate)(billed _ _)).
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yld6 {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yb0v,s)=(None,t) ->Y8e t \/(empty_step s t/\ bill s Yb0v<=118).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
destruct(classical_dec(Yb1M s))as[Pos|Zero];[left;exact(Yb1P s t Code Pos E(or_introl Off))|].
destruct(YdV _ _ _ _ _ _ E)as(x&u&Read&B& ->).
destruct(Yb1N s 32 x Read)as(node&seg&Node&Seg& ->).
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(YdV _ _ _ _ _ _ B)as(y&v&Read2&Call& ->).
destruct(memory s(node+n2w 40)%w)as[sl]eqn:Len;pose proof(Yw2 a node 40 sl y Na Len Read2)as Vy;subst y.
assert(Z:sl=n2w 0).
{ destruct(classical_dec(sl=n2w 0))as[Yes|No];[exact Yes|exfalso;apply Zero;intros node' len N' M'].
unfold Ya in N',Node;rewrite Node in N';injection N' as<-;rewrite Len in M';injection M' as<-.
destruct(N.eq_dec(w2n sl)0)as[W|W];[|lia];exfalso;apply No;rewrite<-(n2w_w2n sl),W;reflexivity. }
subst sl;set(b:=set_var(strlit "sl")(ValWord(n2w 0))a)in*.
pose proof(YHV _ _ _ _ _ b v Call)as Clock.
destruct(Yhl _ _ _ _ _ _ _ Call)as(vs&pc&ls&rt&val&z&done0&Args&Look&Run&Tail& ->).
assert(S:Ya b(strlit "seg")seg)by(unfold b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya b(strlit "sl")(n2w 0))by apply YaT.
destruct(Yb1O b vs seg _ S L Args)as(key&lv&klen&K&Lv&Kl).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")Yb0s pc ls rt).
{ exists vs;auto. }
destruct(Yb0t b z pc ls rt val seg _ key lv klen Code S L K Lv Kl Site Run)as(w& -> &Small&_).
assert(W:w=n2w 0).
{ change(w2n(n2w 0:word 64))with 0 in Small;rewrite<-(n2w_w2n w);f_equal;lia. }
subst w;set(after:=set_var(strlit "pl")(ValWord(n2w 0))(set_locals(locals b)z))in*.
assert(Has:Ya after(strlit "pl")(n2w 0) /\Ya after(strlit "sl")(n2w 0) /\Ya after(strlit "level")level/\Ya after(strlit "node")node).
{ unfold after,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as(Pl&Sl&Current&Nd).
pose proof(Yb11 after _ _ _ _ Pl Sl)as Guard.
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Guard.
rewrite(Yrb _ _ _ _ Guard)in Tail.
destruct(Yka3 after done0 node level Nd Current Pl Tail)as[Nl Ns].
right;split.
2:{ pose proof(Yld5 b z pc ls rt _ seg key lv klen M S L K Lv Kl Site Run)as Price.
eapply N.le_trans;[eapply Yld0;exact Read|].
apply N.le_trans with(6+112);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact Read2|].
apply N.le_trans with(6+106);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld2;[exact Args|exact Look|exact Run]|].
eapply N.le_trans with(25+(40+41));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[exact Price|]]|exact(N.le_refl _)].
rewrite(Yld1 _ _ _ _ _ Guard).
eapply N.le_trans with(10+31);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
assert(Ma:mapped after)by exact(YI _(set_locals ls(dec_clock b))_ _ Run M).
eapply N.le_trans;[eapply Yld4;[exact Ma|exact Tail|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node,level;split;[exact Node|split;[exact Level|]].
split;repeat(eapply Ycw;[discriminate|]);assumption.
Qed.
End Qdr6.
Module Qdr7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QaO QaB QJ Qgt QU Qnt QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qgn QaR Qa6K Qa6L QQ QaA.
Import finite_map.
Import QN QT Qa6K QU QQ QJ Qgt Qa6F QaO Qgn QaB Qnt QFT Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY QdK5.
Local Opaque source_work.
Import Qdr5 Qdr6.
Theorem Yld7 {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yq5,s)=(None,t) ->Y8e t \/(empty_step s t/\ bill s Yq5<=208).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybf(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yq5 in change(evaluate(p,s)=(None,t))in E.
destruct(YcC7 s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrb _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ym2 _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqz _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIu _ _ entry u Code Check)as ->;destruct(Yqz _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybi4 entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y8e fin \/(empty_step z fin/\ bill z actions<=134)).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(Yld6 z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
unfold actions;rewrite(Yld1 _ _ _ _ _ G1),B1,(Yld1 _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1B z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns)Price]].
+left;exact(Yb17(strlit "k")s fin eq_refl P).
+right;split.
2:{ let p:=eval hnf in Yq5 in change(bill s p<=208).
rewrite(Yld1 _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(Ylcz _ _ _ _ Check),(Ylcz _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply Yld4;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply Yld4;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply Ycw;[discriminate|assumption])]].
Qed.
End Qdr7.
Module Qdr8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QaO QaB QJ Qgt QYC QU Qnt QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qa6G Qgn QaR Qbc Qa6K QQ Qa6M QaA.
Import finite_map.
Import QN QT QmA Qa6K QU QQ QJ Qgt Qa6G Qa6F QaO Qgn QaFd QYC QaB Qnt Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY.
Local Opaque source_work.
Import Qdr5 Qdr7.
Theorem Yld8 {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydw,s)=(None,t) ->~inactive(strlit "go")t -> (Yq8 t "level"<Yq8 s "level" \/ (bill s Ydw<=268/\ exists node,Ya s(strlit "node")node/\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdV _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdV _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdV _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdV _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqz _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Yqz _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcZ _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcU s(YcU(set_var(strlit "r")x1 s)(YcU(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcU(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb0b by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaT).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(Yld7 mid z level M Lm Om Choose)as Step.
change(evaluate(YT2,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Yqz _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns)Price]].
+destruct(Yb1G z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yq8 z "level"=Yq8 s "level").
{ apply remaining_frame;[rewrite(Ybf(strlit "klen")Yq5 eq_refl mid z None Choose I)|rewrite(Ybf(strlit "level")Yq5 eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply Yld0;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(Ylcz _ _ _ _ Reset0);fold mid;rewrite(Ylcz _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaW;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply Yld4;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybf(strlit "next_level")Y4G eq_refl z w None Parent I),(Ybf(strlit "next_slot")Y4G eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Yqz _ _ _ _ Rotate)as(a&A&Ra);destruct(Yqz _ _ _ _ Ra)as(b&B&C).
destruct(YcZ _ _ _ _ A)as(va&Va& ->);destruct(YcZ _ _ _ _ B)as(vb&Vb& ->);destruct(YcZ _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybf(strlit "result")Y6h eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yq5 eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybf(strlit "result")Yq5 eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y4G in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ym2 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybf(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End Qdr8.
Module Qdr9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR Qap QaA.
Import finite_map.
Import QN QT QJ Qap Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QbY QaR QaA Qap.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK6.
  Section Unroll.
Context {F:Type} (g:exp 64) (b:prog 64) (Inv:state 64 F->Prop) (last cheap:N).
Variable reserve:state 64 F->N.
Let loop:=While g b.
Let guard:=YF loop.
Hypothesis step:forall s res u,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->YkU res=true ->Inv u \/Yan g u=false.
Hypothesis price_last:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YF b(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s res u k,Inv s ->0<clock s ->evaluate(b,dec_clock s)=(res,u) ->YkU res=true ->Inv u ->source_work YF b(dec_clock s)=Some k ->k+reserve u<=cheap+reserve s.
Theorem Yld9:forall s r t k,Inv s ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YF loop s=Some k ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s.
Proof.
intro s;remember(clock s)as fuel eqn:C;revert s C.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->r t k V E NT W.
assert(Stop:k<=guard+(guard+last) ->exists m f,f 0%nat=s/\rounds g b Inv f m r t/\k<=guard+(guard+last)+N.of_nat m*(guard+cheap)+reserve s).
{ intro B;exists 0%nat,(fun _=>s);split;[reflexivity|split;[split;[intros i _;auto|intros i Bad;lia]|change(N.of_nat 0)with 0;rewrite N.mul_0_l,N.add_0_r;lia]]. }
pose proof E as Whole;pose proof W as Total.
rewrite YaW in W;cbn[loop work_layer]in W;unfold Yan in W.
unfold loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[apply Stop;injection W as<-;unfold guard,loop;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[apply Stop;injection W as<-;unfold guard,loop;lia|].
destruct(clock s=?0)eqn:Z;[apply Stop;injection W as<-;unfold guard,loop;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF b(dec_clock s))as[j J].
pose proof(price_last s res u j V ltac:(lia)B nt J)as Cap.
rewrite<-YaW,J in W.
destruct(YkU res)eqn:R;[|apply Stop;injection W as<-;unfold guard,loop;lia].
assert(tail:evaluate(loop,u)=(r,t))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaD YF loop u)as[a A];unfold loop in A;rewrite A in W;injection W as<-.
destruct(step s res u V ltac:(lia)B R)as[U|Off].
- pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less.
destruct(IH(clock u)ltac:(lia)u eq_refl r t a U tail NT A)as(m&f&Zero& (All&Next) &Cost).
pose proof(price_next s res u j V ltac:(lia)B R U J)as Small.
exists(S m),(fun i=>match i with O=>s|S i=>f i end);split;[reflexivity|split;[split|]].
+intros[|i]Hi;[auto|apply All;lia].
+intros[|i]Hi;[split;[lia|exists res;rewrite Zero;auto]|apply Next;lia].
+rewrite Nat2N.inj_succ;unfold guard,loop in*;nia.
- rewrite YaW in A;cbn[work_layer]in A;rewrite Off in A;injection A as<-.
apply Stop;unfold guard,loop;lia.
Qed.
End Unroll.
End Qdr9.
Module QdrA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QN.
Import Ast.
Import QT Qa3D.
Import list.
Import QaR QaA.
Import finite_map.
Import QN QT QJ QaFh Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QdK4 QdK6.
Import SourceSemantics.
Import Qfy QaFh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK7.
Definition triple_limit:= (node_cells+6)/3+1.
Definition cells_plus:=List.map Yka8(List.seq 0(N.to_nat(node_cells+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.
Lemma node_triple_listed w:ordinaryDomain w ->List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
assert(In:forall j,j<node_cells+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold Yka8;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YCt w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (node_cells+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intro H;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<node_cells)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold Yka8;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybu5 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End QdrA.
Module QdrB.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Lemma YldA {A}(l r:list A):NoDup l ->NoDup r -> (forall x,In x l ->~In x r) ->NoDup(l++r).
Proof.
intros D E;induction D as[|a l F D IH];intro Apart;[exact E|].
constructor.
- rewrite in_app_iff;intros[Bad|Bad];[contradiction|exact(Apart a(or_introl eq_refl)Bad)].
- apply IH;intros x H;apply Apart;right;exact H.
Qed.
Lemma two_cells {A} (cells:list A) (x:nat->A) (child:A->A)a c:length cells<2*(c+1) -> (forall i,i<=c ->In(x(a+i))cells/\ In(child(x(a+i)))cells) -> (forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) -> (forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YldA;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(I:incl(nodes++map child nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(Live i Hi)). }
pose proof(NoDup_incl_length E I)as L;unfold nodes in L;rewrite length_app,!length_map,length_seq in L;lia.
Qed.
End QdrB.
Module QdrC.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdrB.
Lemma three_cells {A} (cells:list A) (x:nat->A) (mid child:A->A)a c:length cells<3*(c+1) -> (forall i,i<=c ->In(x(a+i))cells/\ In(mid(x(a+i)))cells/\ In(child(x(a+i)))cells) -> (forall i j,i<=c ->j<=c ->x(a+i)<>child(x(a+j))) -> (forall i j,i<=c ->j<=c ->x(a+i)<>mid(x(a+j))) -> (forall y z,mid y=mid z ->y=z) -> (forall y,mid(mid y)=child y) -> (forall y z,child y=child z ->y=z) ->exists i j,i<j<=c/\x(a+i)=x(a+j).
Proof.
intros Size Live Apart Gap Mono Twice Inj;apply NNPP;intro No.
set(nodes:=map(fun i=>x(a+i))(seq 0(S c))).
assert(D:NoDup nodes).
{ apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros i j Hi Hj Eq;apply in_seq in Hi,Hj.
destruct(Nat.lt_trichotomy i j)as[Lt|[Same|Lt]];[|exact Same|];exfalso;apply No.
- exists i,j;split;[lia|exact Eq].
- exists j,i;split;[lia|symmetry;exact Eq]. }
assert(R:forall y,In y nodes ->exists i,i<=c/\ y=x(a+i)).
{ intros y H;apply in_map_iff in H as(i& <- &H);apply in_seq in H;exists i;split;[lia|reflexivity]. }
assert(E:NoDup(nodes++map child nodes)).
{ apply YldA;[exact D|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Inj u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ G)as(i&Hi&Eq);destruct(R _ B)as(j&Hj& ->).
apply(Apart i j Hi Hj);symmetry;exact Eq. }
assert(T:NoDup((nodes++map child nodes)++map mid nodes)).
{ apply YldA;[exact E|apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(Mono u v H)|exact D]|].
intros y G B;apply in_map_iff in B as(z& <- &B).
destruct(R _ B)as(j&Hj& ->).
apply in_app_iff in G as[G|G].
- destruct(R _ G)as(i&Hi&Eq);exact(Gap i j Hi Hj(eq_sym Eq)).
- apply in_map_iff in G as(z&Eq&G);destruct(R _ G)as(i&Hi& ->).
rewrite<-Twice in Eq;apply Mono in Eq;exact(Gap j i Hj Hi(eq_sym Eq)). }
assert(I:incl((nodes++map child nodes)++map mid nodes)cells).
{ intros y H;apply in_app_iff in H as[H|H];[apply in_app_iff in H as[H|H]|].
- destruct(R _ H)as(i&Hi& ->);exact(proj1(Live i Hi)).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj2(proj2(Live i Hi))).
- apply in_map_iff in H as(z& <- &H);destruct(R _ H)as(i&Hi& ->);exact(proj1(proj2(Live i Hi))). }
pose proof(NoDup_incl_length T I)as L;unfold nodes in L;rewrite !length_app,!length_map,length_seq in L;lia.
Qed.
End QdrC.
Module QdrD.
Import Arith Lia List Stdlib.Logic.Classical.
Import QdrB.
Section Pack.
Context {A:Type} (step:A->A) (cells:list A) (xs:list A).
Hypothesis mono:forall x y,step x=step y ->x=y.
Fixpoint lanes(n:nat):list A:=match n with|0=>nil|S m=>xs++map step(lanes m)end.
Lemma YldB n z:In z(lanes n) ->exists j x,j<n/\ In x xs/\ z=Nat.iter j step x.
Proof.
revert z;induction n as[|n IH];intros z H;[contradiction|].
cbn[lanes]in H;apply in_app_iff in H as[H|H].
- exists 0,z;split;[lia|auto].
- apply in_map_iff in H as(w& <- &H);destruct(IH w H)as(j&x&J&X& ->).
exists(S j),x;split;[lia|split;[exact X|reflexivity]].
Qed.
Lemma YldC n:length(lanes n)=n*length xs.
Proof. induction n;[reflexivity|cbn[lanes];rewrite length_app,length_map,IHn;reflexivity]. Qed.
Lemma YldD n:NoDup xs -> (forall x y,In x xs ->In y xs ->forall j,j<n ->x<>step(Nat.iter j step y)) ->NoDup(lanes n).
Proof.
intros D;induction n as[|n IH];intro Apart;[constructor|].
cbn[lanes];apply YldA;[exact D| |].
- apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply IH;intros x y X Y j J;exact(Apart x y X Y j ltac:(lia)).
- intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(YldB n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
Qed.
Lemma YldE n:NoDup xs -> (forall x y,In x xs ->In y xs ->forall j,S j<n ->x<>step(Nat.iter j step y)) -> (forall y,In y xs ->forall j,j<n ->In(Nat.iter j step y)cells) ->n*length xs<=length cells.
Proof.
intros D Apart Live;rewrite<-YldC;destruct n as[|n];[cbn;lia|].
apply NoDup_incl_length.
- cbn[lanes];apply YldA;[exact D| |].
+apply NoDup_map_NoDup_ForallPairs;[intros u v _ _ H;exact(mono _ _ H)|].
apply YldD;[exact D|intros x y X Y j J;apply Apart;auto;lia].
+intros x X H;apply in_map_iff in H as(w&Eq&H).
destruct(YldB n w H)as(j&y&J&Y& ->).
apply(Apart x y X Y j ltac:(lia));symmetry;exact Eq.
- intros z H;destruct(YldB _ _ H)as(j&x&J&X& ->);exact(Live x X j J).
Qed.
End Pack.
Lemma YldF {W:Type} (x:nat->W)c: (exists i j,i<j<=c/\x i=x j) ->exists i j,i<j<=c/\x i=x j/\forall u v,u<v<j ->x u<>x v.
Proof.
induction c as[|c IH];intros(i&j&L&E);[lia|].
destruct(classic(exists u v,u<v<=c/\x u=x v))as[H|H].
- destruct(IH H)as(u&v&B&Eq&D);exists u,v;split;[lia|auto].
- exists i,j;split;[exact L|split;[exact E|]];intros u v B Eq;apply H;exists u,v;split;[lia|exact Eq].
Qed.
End QdrD.
Module QdrE.
Import Arith Lia List Stdlib.Logic.Classical.
Import ListNotations.
Import QdrC QdrD.
Section Walk.
Context {W V:Type} (zero:V) (word:W->V) (mid child:W->W) (cell:W->W->Prop).
Variables(x sl:nat->W) (mem:nat->W->V) (nodes:list W).
Variables(a n cmax:nat) (tag:V).
Variable step:W->W.
Variable qmax:nat.
Hypothesis word_inj:forall u v,word u=word v ->u=v.
  Hypothesis in_nodes:forall i,i<=cmax ->In(x(a+i))nodes/\ In(mid(x(a+i)))nodes/\ In(child(x(a+i)))nodes.
Hypothesis small:length nodes<3*cmax.
Hypothesis mono:forall y z,mid y=mid z ->y=z.
Hypothesis twice:forall y,mid(mid y)=child y.
Hypothesis cache:forall y,cell y(mid y).
Hypothesis child_inj:forall y z,child y=child z ->y=z.
Hypothesis tags:forall i,i<n ->mem(a+i)(x(a+i))=tag.
Hypothesis nz:tag<>zero.
Hypothesis other:forall i,i<=n ->word(x(a+i))<>tag.
Hypothesis nonzero:forall i,i<=n ->word(x(a+i))<>zero.
Hypothesis next_cell:forall i,i<n ->sl(a+S i)=child(x(a+i)).
Hypothesis next_node:forall i,i<n ->mem(a+S i)(sl(a+S i))=word(x(a+S i)).
Hypothesis cleared:forall i c,i<n ->cell(x(a+i))c ->c<>sl(a+i) ->mem(a+S i)c=zero.
Hypothesis kept:forall i c,i<n ->~(cell(x(a+i))c/\c<>sl(a+i)) ->mem(a+S i)c=mem(a+i)c.
Lemma falls i d c:i+d<=n ->mem(a+(i+d))c=mem(a+i)c \/mem(a+(i+d))c=zero.
Proof.
induction d as[|d IH];intro Le;[left;now rewrite Nat.add_0_r|].
replace(i+S d)with(S(i+d))by lia.
destruct(classic(cell(x(a+(i+d)))c/\c<>sl(a+(i+d))))as[[C D]|Out].
- right;exact(cleared(i+d)c ltac:(lia)C D).
- rewrite(kept(i+d)c ltac:(lia)Out);exact(IH ltac:(lia)).
Qed.
Lemma second_lap i p t:x(a+i)=x(a+(i+p)) ->i+p+t<=n ->x(a+(i+t))=x(a+(i+p+t)).
Proof.
intros Same;induction t as[|t IH];intro Le;[now rewrite !Nat.add_0_r|].
specialize(IH ltac:(lia)).
replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
pose proof(next_node(i+t)ltac:(lia))as First;pose proof(next_node(i+p+t)ltac:(lia))as Second.
rewrite(next_cell(i+t)ltac:(lia))in First;rewrite(next_cell(i+p+t)ltac:(lia)),<-IH in Second.
destruct(falls(S(i+t))p(child(x(a+(i+t))))ltac:(lia))as[Keep|Zero];replace(S(i+t)+p)with(S(i+p+t))in*by lia.
- apply word_inj;congruence.
- exfalso;apply(nonzero(S(i+p+t))ltac:(lia));congruence.
Qed.
Hypothesis inj_step:forall y z,step y=step z ->y=z.
Hypothesis listed:forall i,i<=cmax ->forall j,j<4 ->In(Nat.iter j step(x(a+i)))nodes.
Hypothesis writes:forall y j,S j<4 ->cell y(step(Nat.iter j step y)).
Hypothesis fewer:length nodes<4*qmax.
Theorem YldG:cmax+qmax+2<=n ->exists i p,0<p/\i+p<=n/\x(a+i)=x(a+(i+p)) /\sl(a+i)=sl(a+(i+p)) /\(forall c,mem(a+i)c=mem(a+(i+p))c) /\1<=i.
Proof.
intro Long.
assert(Apart:forall i j,i<=cmax ->j<=cmax ->x(a+i)<>child(x(a+j))).
{ intros i j I J Eq;pose proof(tags i ltac:(lia))as T;rewrite Eq in T.
pose proof(next_node j ltac:(lia))as Ptr;rewrite next_cell in Ptr by lia.
pose proof(other(S j)ltac:(lia))as Diff;pose proof(nonzero(S j)ltac:(lia))as Live.
destruct(falls 0 i(child(x(a+j)))ltac:(lia))as[A|A];destruct(falls 0(S j) (child(x(a+j)))ltac:(lia))as[B|B];cbn in A,B;congruence. }
  assert(Repeat:exists i j,i<j<=cmax/\ x(a+i)=x(a+j)).
{ apply NNPP;intro No.
assert(Gap:forall i j,S i<=cmax ->S j<=cmax ->x(a+S i)<>mid(x(a+S j))).
{ intros i j I J Eq.
destruct(Nat.lt_ge_cases(S j) (S i))as[L|L].
- assert(Away:x(a+S i)<>sl(a+S j)).
{ rewrite next_cell by lia;exact(Apart(S i)j I ltac:(lia)). }
assert(C:cell(x(a+S j))(x(a+S i)))by(rewrite Eq;apply cache).
pose proof(cleared(S j)_ ltac:(lia)C Away)as Z.
pose proof(tags(S i)ltac:(lia))as T.
destruct(falls(S(S j)) (S i-S(S j)) (x(a+S i))ltac:(lia))as[H|H];replace(S(S j)+(S i-S(S j)))with(S i)in H by lia;congruence.
- assert(C:cell(x(a+S i))(child(x(a+S j))))by(rewrite Eq,<-twice;apply cache).
assert(Away:child(x(a+S j))<>sl(a+S i)).
{ rewrite next_cell by lia;intro E;apply child_inj in E;apply No;exists i,(S j);split;[lia|symmetry;exact E]. }
pose proof(cleared(S i)_ ltac:(lia)C Away)as Z.
pose proof(next_node(S j)ltac:(lia))as T;rewrite next_cell in T by lia.
pose proof(nonzero(S(S j))ltac:(lia))as Nz.
destruct(falls(S(S i)) (j-i) (child(x(a+S j)))ltac:(lia))as[H|H];replace(S(S i)+(j-i))with(S(S j))in H by lia;congruence. }
destruct(three_cells nodes(fun i=>x(a+S i))mid child 0(cmax-1)ltac:(lia)ltac:(intros i Hi;cbn[Nat.add];apply in_nodes;lia)ltac:(intros i j I J;cbn[Nat.add];apply Apart;lia)ltac:(intros i j I J;cbn[Nat.add];apply Gap;lia)mono twice child_inj)as(i&j&L&E).
apply No;exists(S i),(S j);split;[lia|exact E]. }
destruct(YldF(fun i=>x(a+i))cmax Repeat)as(i&j&Ord&Same&Dist).
set(p:=j-i);replace j with(i+p)in*by lia.
assert(P:0<p)by lia.
assert(Short:p<=qmax).
{ destruct(Nat.le_gt_cases p qmax)as[H|H];[exact H|exfalso].
set(ys:=map(fun u=>x(a+(i+S u)))(seq 0 qmax)).
assert(Which:forall y,In y ys ->exists u,u<qmax/\ y=x(a+(i+S u))).
{ intros y Y;apply in_map_iff in Y as(u& <- &U);apply in_seq in U;exists u;split;[lia|reflexivity]. }
assert(B:4*length ys<=length nodes).
{ apply(YldE step nodes ys inj_step).
- apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
intros u v U Vv Eq;apply in_seq in U,Vv.
destruct(Nat.lt_trichotomy u v)as[Huv|[Huv|Huv]];[|exact Huv|];exfalso.
+exact(Dist(i+S u) (i+S v)ltac:(lia)Eq).
+exact(Dist(i+S v) (i+S u)ltac:(lia) (eq_sym Eq)).
- intros y z Y Z d D Eq.
destruct(Which y Y)as(u&U& ->);destruct(Which z Z)as(v&Vv& ->).
assert(Away:x(a+(i+S u))<>sl(a+(i+S v))).
{ replace(i+S v)with(S(i+v))by lia;rewrite next_cell by lia;apply Apart;lia. }
pose proof(cleared(i+S v)_ ltac:(lia) (eq_ind_r(cell(x(a+(i+S v)))) (writes _ d D)Eq)Away)as Gone.
pose proof(second_lap i p(S u)Same ltac:(lia))as Again.
pose proof(tags(i+p+S u)ltac:(lia))as Tag;rewrite<-Again in Tag.
destruct(falls(S(i+S v))(i+p+S u-S(i+S v))(x(a+(i+S u)))ltac:(lia))as[F|F];replace(S(i+S v)+(i+p+S u-S(i+S v)))with(i+p+S u)in F by lia;congruence.
- intros y Y d D;destruct(Which y Y)as(u&U& ->);apply listed;lia. }
unfold ys in B;rewrite length_map,length_seq in B;lia. }
  assert(Cells:forall t,i+p+S t<=n ->sl(a+(i+S t))=sl(a+(i+p+S t))).
{ intros t Le;replace(i+S t)with(S(i+t))by lia;replace(i+p+S t)with(S(i+p+t))by lia.
rewrite !next_cell by lia;f_equal;exact(second_lap i p t Same ltac:(lia)). }
  assert(Quiet:forall t c,t<=p ->mem(a+(i+p+1+t))c=mem(a+(i+p+1))c).
{ induction t as[|t IH];intros c Le;[now rewrite Nat.add_0_r|].
rewrite<-(IH c ltac:(lia));replace(i+p+1+S t)with(S(i+p+1+t))by lia.
destruct(classic(cell(x(a+(i+p+1+t)))c/\c<>sl(a+(i+p+1+t))))as[[C D]|Out];[|exact(kept(i+p+1+t)c ltac:(lia)Out)].
rewrite(cleared(i+p+1+t)c ltac:(lia)C D).
pose proof(second_lap i p(S t)Same ltac:(lia))as Node;pose proof(Cells t ltac:(lia))as Cell.
replace(i+p+1+t)with(i+p+S t)in*by lia.
rewrite<-Node in C;rewrite<-Cell in D.
pose proof(cleared(i+S t)c ltac:(lia)C D)as Z.
destruct(falls(S(i+S t))(p-1)c ltac:(lia))as[K|K];replace(S(i+S t)+(p-1))with(i+p+S t)in K by lia;congruence. }
exists(i+p+1),p.
assert(Later:x(a+(i+p+1))=x(a+(i+p+1+p))).
{ pose proof(second_lap i p 1 Same ltac:(lia))as One.
pose proof(second_lap i p(1+p)Same ltac:(lia))as Two.
replace(i+(1+p))with(i+p+1)in Two by lia;replace(i+p+(1+p))with(i+p+1+p)in Two by lia;exact Two. }
split;[exact P|split;[lia|split;[exact Later|split;[|split;[|lia]]]]].
- pose proof(Cells p ltac:(lia))as K;replace(i+S p)with(i+p+1)in K by lia;replace(i+p+S p)with(i+p+1+p)in K by lia;exact K.
- intro c;symmetry;exact(Quiet p c(Nat.le_refl p)).
Qed.
End Walk.
End QdrE.
Module QdrF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QaO QaB QJ Qgt QU Qnt QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qgn QaR Qa6K Qa6L QQ QaA.
Import finite_map.
Import QN QT Qa6K QU QQ QJ Qgt Qa6F QaO Qgn QaB Qnt QFT Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY QdK5.
Local Opaque source_work.
Import Qdr5 Qdr6.
Theorem YldH {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->inactive(strlit "go")s ->evaluate(Yq5,s)=(None,t) ->Y8e t \/(empty_step s t/\ bill s Yq5<=208/\ forall a,Ya s(strlit "node")a ->memory s a=panSem.Word(n2w 2)).
Proof.
intros M Level Off E;pose proof(proj1 M)as Code.
assert(Keep:forall p(u v:state 64 F),framed(strlit "go")p=true ->inactive(strlit "go")u ->evaluate(p,u)=(None,v) ->inactive(strlit "go")v).
{ intros p u v Fr O R;unfold inactive,Ya in*;rewrite(Ybf(strlit "go")p Fr u v None R I);exact O. }
let p:=eval hnf in Yq5 in change(evaluate(p,s)=(None,t))in E.
destruct(YcC7 s t E)as(node&N).
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrb _ _ _ _ Guard)in E;left;left;eapply Keep;[|exact Off|exact E];reflexivity.
- rewrite(Ym2 _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&Read&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqz _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIu _ _ entry u Code Check)as ->;destruct(Yqz _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybi4 entry z node Code En Inval)as[Loc _].
assert(Same:forall k,k<>strlit "k" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k D;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code).
assert(Oz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Same by discriminate;exact Off).
assert(Lz:Ya z(strlit "level")level)by(unfold Ya;rewrite Same by discriminate;exact Level).
assert(Mz:mapped z)by exact(YI _ entry _ _ Inval M).
lazymatch type of Choose with evaluate(?q,_)=_=>set(actions:=q)in*end.
assert(Step:Y8e fin \/(empty_step z fin/\ bill z actions<=134/\ memory s node=panSem.Word(n2w 2))).
{ pose proof Choose as Split1;unfold actions in Split1;rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1.
destruct(eval z _)as[[[w]| |]|]eqn:G1 in Split1;try discriminate Split1;destruct(negb _)eqn:B1 in Split1.
- left;left;eapply Keep;[|exact Oz|exact Split1];reflexivity.
- pose proof Split1 as Split2;rewrite evaluate_eqn in Split2;cbn[evaluate_body]in Split2.
destruct(eval z _)as[[[w2]| |]|]eqn:G2 in Split2;try discriminate Split2;destruct(negb _)eqn:B2 in Split2.
+destruct(Yld6 z fin level Mz Lz Oz Split2)as[P|[F0 Cost]];[left;exact P|right;split;[exact F0|]].
split.
2:{ pose proof(QCz.YeSr s _ _ _ _ N Read)as V.
change(val=Val(memory s(node+(n2w 0+n2w 0))%w))in V.
assert(E0:(node+(n2w 0+n2w 0))%w=node)by(rewrite<-(n2w_w2n node),!word_add_n2w,N.add_0_r;reflexivity).
rewrite E0 in V.
destruct(memory s node)as[tag]eqn:Kind;subst val.
- assert(Key:Ya z(strlit "k")tag).
{ unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Qw8.eq_guard z _ _ _ _ Key G2)as Eq.
destruct(bool_decide _)eqn:B in Eq;[apply bool_decide_spec in B;subst tag;reflexivity|subst w2;vm_compute in B2;discriminate].
}
unfold actions;rewrite(Yld1 _ _ _ _ _ G1),B1,(Yld1 _ _ _ _ _ G2),B2.
eapply N.le_trans with(8+(8+118));[apply N.add_le_mono;[vm_compute;discriminate|apply N.add_le_mono;[vm_compute;discriminate|exact Cost]]|exact(N.le_refl _)].
+left;exact(Yb1B z fin Split2(or_introl Oz)). }
destruct Step as[P|[(n&l&Nz&Lv&Nl&Ns) [Price Kind]]].
+left;exact(Yb17(strlit "k")s fin eq_refl P).
+right;split.
2:{ split;[|intros a Ha;change(Ya s(strlit "node")node)in N;unfold Ya in Ha,N;rewrite N in Ha;injection Ha as<-;exact Kind]. let p:=eval hnf in Yq5 in change(bill s p<=208).
rewrite(Yld1 _ _ _ _ _ Guard).
eapply N.le_trans with(8+200);[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact Read|].
eapply N.le_trans with(8+(1+191));[apply N.add_le_mono;[vm_compute;discriminate|]|exact(N.le_refl _)].
fold entry;rewrite(Ylcz _ _ _ _ Check),(Ylcz _ _ _ _ Inval).
apply N.add_le_mono_l.
eapply N.le_trans with(23+(1+(33+134)));[apply N.add_le_mono;[|apply N.add_le_mono_l,N.add_le_mono;[|exact Price]]|exact(N.le_refl _)].
- eapply N.le_trans;[eapply Yld4;[exact M|exact Check|vm_compute;reflexivity]|vm_compute;discriminate].
- eapply N.le_trans;[eapply Yld4;[exact M|exact Inval|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists n,l;unfold Ya in Nz,Lv;rewrite Same in Nz,Lv by discriminate.
split;[exact Nz|split;[exact Lv|split;(eapply Ycw;[discriminate|assumption])]].
Qed.
End QdrF.
Module QdrG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QaO QaB QJ Qgt QYC QU Qnt QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6F Qa6G Qgn QaR Qbc Qa6K QQ Qa6M QaA.
Import finite_map.
Import QN QT QmA Qa6K QU QQ QJ Qgt Qa6G Qa6F QaO Qgn QaFd QYC QaB Qnt Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY.
Local Opaque source_work.
Import Qdr5 QdrF.
Theorem YldI {F}(s t:state 64 F)level:mapped s ->Ya s(strlit "level")level ->evaluate(Ydw,s)=(None,t) ->~inactive(strlit "go")t -> (Yq8 t "level"<Yq8 s "level" \/ (bill s Ydw<=268/\ exists node,Ya s(strlit "node")node/\memory s node=panSem.Word(n2w 2) /\Ya t(strlit "level")level/\Ya t(strlit "slot")(node+n2w 48)%w)) /\ (forall slot,Ya s(strlit "slot")slot ->slot<>n2w 0 ->FLOOKUP(locals t)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
Proof.
intros M Level Run On;pose proof(proj1 M)as Code.
destruct(YdV _ _ _ _ _ _ Run)as(x1&u1&R1&Run1& ->).
destruct(YdV _ _ _ _ _ _ Run1)as(x2&u2&R2&Run2& ->).
destruct(YdV _ _ _ _ _ _ Run2)as(x3&u3&R3&Run3& ->).
destruct(YdV _ _ _ _ _ _ Run3)as(x4&u4&R4&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yqz _ _ _ _ Run4)as(v&Reset&Rest).
destruct(Yqz _ _ _ _ Rest)as(z&Choose&Last).
pose proof Reset as Reset0;destruct(YcZ _ _ _ _ Reset)as(zero& [= <-] & ->).
set(mid:=set_var(strlit "go")(ValWord(n2w 0))entry)in*.
assert(Keep:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level";"go"]) ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
{ intros k Out;cbn in Out;unfold mid,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[exfalso;subst;tauto|]);reflexivity. }
assert(Out:forall k,~List.In k(map strlit["r";"next_node";"next_slot";"next_level"]) ->FLOOKUP(locals(YcU s(YcU(set_var(strlit "r")x1 s)(YcU(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s))(YcU(set_var(strlit "next_slot")x3(set_var(strlit "next_node")x2(set_var(strlit "r")x1 s)))u4(strlit "next_level"))(strlit "next_slot"))(strlit "next_node"))(strlit "r")))k=FLOOKUP(locals u4)k).
{ intros k O;cbn in O;rewrite !Yb0b by(intros<-;tauto);reflexivity. }
assert(Lm:Ya mid(strlit "level")level)by(unfold Ya;rewrite Keep by(cbn;intuition discriminate);exact Level).
assert(Om:inactive(strlit "go")mid)by(unfold inactive,mid;apply YaT).
assert(Go:~inactive(strlit "go")u4).
{ intro O;apply On;unfold inactive,Ya in*;rewrite Out by(cbn;intuition discriminate);exact O. }
pose proof(YldH mid z level M Lm Om Choose)as Step.
change(evaluate(YT2,z)=(None,u4))in Last.
pose proof Last as Tail;rewrite insertion_tail_shape in Tail;destruct(Yqz _ _ _ _ Tail)as(w&Parent&Rotate).
split.
- destruct Step as[Fall|[(node&lv&Nm&Lv&Nl&Ns) [Price Kind]]].
+destruct(Yb1G z u4 Fall Last)as[O|Less];[contradiction|left].
rewrite(remaining_frame u4 _ "level")by(apply Out;cbn;intuition discriminate).
assert(Sz:Yq8 z "level"=Yq8 s "level").
{ apply remaining_frame;[rewrite(Ybf(strlit "klen")Yq5 eq_refl mid z None Choose I)|rewrite(Ybf(strlit "level")Yq5 eq_refl mid z None Choose I)];apply Keep;cbn;intuition discriminate. }
rewrite<-Sz;exact Less.
+right;split.
{ eapply N.le_trans;[eapply Yld0;exact R1|].
eapply N.le_trans with(2+266);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact R2|].
eapply N.le_trans with(2+264);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact R3|].
eapply N.le_trans with(2+262);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
eapply N.le_trans;[eapply Yld0;exact R4|].
eapply N.le_trans with(2+260);[apply N.add_le_mono;[exact(N.le_refl _)|]|exact(N.le_refl _)].
fold entry;rewrite(Ylcz _ _ _ _ Reset0);fold mid;rewrite(Ylcz _ _ _ _ Choose).
eapply N.le_trans with(1+(2+(1+(208+48))));[|exact(N.le_refl _)].
apply N.add_le_mono_l,N.add_le_mono.
- unfold bill;rewrite YaW;exact(N.le_refl _).
- apply N.add_le_mono_l,N.add_le_mono;[exact Price|].
assert(Mz:mapped z)by exact(YI _ mid _ _ Choose M).
eapply N.le_trans;[eapply Yld4;[exact Mz|exact Last|vm_compute;reflexivity]|vm_compute;discriminate]. }
exists node.
assert(Lv':lv=level)by(unfold Ya in*;rewrite Lm in Lv;injection Lv as EqL;exact(eq_sym EqL));subst lv.
split;[unfold Ya in*;rewrite Keep in Nm by(cbn;intuition discriminate);exact Nm|].
split;[exact(Kind node Nm)|].
assert(Nw:Ya w(strlit "next_level")level/\Ya w(strlit "next_slot")(node+n2w 48)%w).
{ unfold Ya;rewrite(Ybf(strlit "next_level")Y4G eq_refl z w None Parent I),(Ybf(strlit "next_slot")Y4G eq_refl z w None Parent I);exact(conj Nl Ns). }
destruct(Yqz _ _ _ _ Rotate)as(a&A&Ra);destruct(Yqz _ _ _ _ Ra)as(b&B&C).
destruct(YcZ _ _ _ _ A)as(va&Va& ->);destruct(YcZ _ _ _ _ B)as(vb&Vb& ->);destruct(YcZ _ _ _ _ C)as(vc&Vc& ->).
destruct Nw as[Nw1 Nw2];unfold Ya in Nw1,Nw2;cbn[eval set_var set_locals locals]in Vb,Vc.
rewrite !FLOOKUP_UPDATE in Vb,Vc;cbn in Vb,Vc;rewrite Nw2 in Vb;rewrite Nw1 in Vc;injection Vb as<-;injection Vc as<-.
split;unfold Ya;rewrite Out by(cbn;intuition discriminate);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros slot Sl Nz;rewrite Out by(cbn;intuition discriminate).
rewrite(Ybf(strlit "result")Y6h eq_refl w u4 None Rotate I).
assert(Sz:Ya z(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yq5 eq_refl mid z None Choose I),Keep by(cbn;intuition discriminate);exact Sl. }
assert(Rz:FLOOKUP(locals z)(strlit "result")=FLOOKUP(locals s)(strlit "result")).
{ rewrite(Ybf(strlit "result")Yq5 eq_refl mid z None Choose I);apply Keep;cbn;intuition discriminate. }
rewrite<-Rz;unfold Y4G in Parent.
pose proof(branch_guard z _ slot(n2w 0)Sz)as Guard;destruct(bool_decide(slot=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ym2 _ _ _ _ Guard)in Parent;lazymatch type of Parent with evaluate(?q,z)=_=>exact(Ybf(strlit "result")q eq_refl z w None Parent I)end.
Qed.
End QdrG.
Module QdrH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QaO QJ QU Qnt Qiz QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K QaA.
Import finite_map.
Import QN QT QmA Qiz Qa6K QU QJ QaO Qnt QaFh Q0y QaFj QaFm QaFp Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK8 QaFu QaK9 QdK4 QdK6.
Import SourceSemantics.
Import QaFh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdK7 QdrE QdrA QdrG.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdK7.walking entry extra).
Theorem triple_rounds f m r t:rounds Yev Ydw walking f m r t ->r<>Some TimeOut ->Yq8(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y2f entry(f i) /\evaluate(Ydw,dec_clock(f i))=(None,f(S i)) /\Y2f entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkaH _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yq8(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yq8(f(S i))"level"<Yq8(f i)"level" \/ (Yq8(f(S i))"level"=Yq8(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\ exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybf(strlit "klen")Ydw eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(Yka1 level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yq8(f(Datatypes.S(b+i)))"level"=Yq8(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCK(f i)"node");set(sl:=fun i=>YcCK(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YKy _ _ _ N);exact D. }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YKy _ _ _ N),(YKy _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=if bool_decide(YbuB(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YKy _ _ _ N),(YKy _ _ _ S);exact(Data c). }
destruct(YldG(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybu5 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed,Dom;lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(YldI(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yq8(f(Datatypes.S(b+i)))"level"<Yq8(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YKy _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkaC _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkaC _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkaC _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YKy _ _ _ N')in*;rewrite(YKy _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkaC _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;apply Dom;lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\ FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\ Ybui(f(b+(i+q))%nat)=Ybui(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YKy _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkaC _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(Yka7 Yev Ydw walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCV entry _ _ R1 R2).
*apply YkaG;intros k K;cbn[YcCT List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YKy _ _ _ U),(YKy _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YKy _ _ _ U),(YKy _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold YbvD;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.
End Count.
End QdrH.
Module QdrI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA QaN QaO QJ QU Qnt Qiz QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import QaR Qa6K Qap QaA.
Import finite_map.
Import QN QT QmA Qiz Qa6K Qa6P QU QJ Qap QaO Qnt Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import QaK9 QdK4 QdK6.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdK7 Qdr5 Qdr8 Qdr9 QdrA QdrH.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While Yev Ydw.
Local Abbreviation walking:=(QdK7.walking entry extra).
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Ydw,dec_clock s)=(None,u) ->Y2f entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Ydw,dec_clock s)=(res,u) ->res<>Some TimeOut ->source_work YF Ydw(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Ydw,dec_clock s)=(None,u) ->walking u ->source_work YF Ydw(dec_clock s)=Some k ->k<=cheap.
Theorem priced_descent s r t k:walking s ->Yq8 s "level"<=top ->evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YF loop s=Some k ->k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(Yld9 Yev Ydw walking last 268(fun z=>Yq8 z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkaH _ _ _ Run Rep);subst res.
destruct(YkaI entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkaH _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(Yld8(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yq8 u "level"<Yq8 a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yq8 u "level"=Yq8 a "level").
{ apply remaining_frame;[exact(Ybf(strlit "klen")Ydw eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top f m r t Rounds NT Top)as M.
change(YF(While Yev Ydw))with 4 in Cost;nia.
Qed.
End Count.
End QdrI.
Module QdrJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QmA Qnz QaN QJ QcZ QU Qnt Qiz QN.
Import Ast.
Import QT Qa3D.
Import list.
Import Qgn QaR QQ Qap QaA.
Import finite_map.
Import QN QT QmA Qiz Qnz Qa6P QcZ QU Qb5 QPl QQ QJ Qap Qgn Qnt Q0y QaFj QaFm QaFn Qab QaA QaR.
Import FunctionalExtensionality.
Import QaFu QaK5 QaK9 Qa7m QG Qbu QdK7 QdIv QdIt QaQz Qh9 QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Ydw.
  Import QdrI QdrA.
Definition capped_loop:=4+(4+last_row)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y2f s u ->exists w,eval u Yev=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[Yev Yv8 eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Theorem capped_loop_work s:reached root start(While Yev Ydw)s ->mapped s ->Y2f s s ->Qb5.Ybr s(While Yev Ydw)capped_loop.
Proof.
intros At M Run r t k E NT W.
set(extra:=fun u=>reached root start(While Yev Ydw)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Ydw(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run Yev Ydw u w G Nz ltac:(lia))). }
refine(QdrI.priced_descent s extra 64 last_row next_row _ _ _ s r t k _ _ E NT W).
- intros a u(R&A&Ma)Pos Rn U;destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run Yev Ydw a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YI _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(last_row_price start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact At|exact M]].
- destruct(YcZo start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkOG start s(proj1 M0)At)as(len&L&Small).
unfold YNv at 1 in Rest;unfold Yu0 in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s -> (forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qb5.Ybr(set_var key v s)q n) ->Qb5.Ybr s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPd;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While Yev Ydw)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb5.Ybr s(While Yev Ydw) (8+last_row).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YF(While Yev Ydw)+(YF(While Yev Ydw)+last_row)*1).
{ eapply(YnU YF Yev Ydw(fun st j=>st=s/\j=1)last_row);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(last_row_price start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run Yev Ydw s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvH _ _ Rn)|exact(Bad(YcC9(dec_clock s)u Rn))]. }
change(YF(While Yev Ydw))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0)) (Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While Yev Ydw) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget:Yb0 root start(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros s r t k At M;revert r t k;change(Qb5.Ybr s(Yh guestFn__mpt_insert_node)capped_insertion).
destruct(YbGU start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While Yev Ydw)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIX(While Yev Ydw) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Loop M _).
assert(Scalars:YbuW YbuV entry).
{ intros key In;cbn[YbuV List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:YbuA entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).
Print insertion_literal.
End QdrJ.
Module QdrK.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alist.
Import QJ Qf1 QmQ QbY Qa6Q QfV QcO QjT Qgr QdKA QdK8 QdKC QdKD QnC Qfc Qaw Qdq.
Open Scope N_scope.
Import QyA QdKW.
Theorem deletion_covered:Yjq(Yh guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YkaM)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with small_deletion;exact(Ykdg start M B Descent).
Qed.
Local Transparent over walk_row YbFg.
Import QdrJ.
Theorem insert_covered:Yjq(Yh guestFn__mpt_insert_node)insertion_literal.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YcE));intros input ctxt s0 k(D&M&_);unfold start_setup in D.
pose proof(Yab _ _ _ D)as B;change(base_addr(set_clock k s0)=n2w 2701131776)in B.
exact(capped_insert_budget(set_clock k s0)M B).
Qed.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",QdqQ.fill_price)].
Definition leaf_cost(m:list(mlstring*N))p:=match YmK(over m)2 p with Some k=>k|None=>0 end.
Definition YldJ:=(strlit "_mpt_delete_node",deletion_literal+33)::trie_layers.
Definition YldK:N:=Eval vm_compute in leaf_cost YldJ(Yh guestFn_node_rlp).
Definition YldL:=(strlit "node_rlp",YldK)::YldJ.
Definition YldM:N:=Eval vm_compute in leaf_cost YldL(Yh guestFn_node_hash).
Definition set_price:N:=Eval vm_compute in match YmK(over([(strlit "node_hash",YldM);(strlit "node_rlp",YldK);(strlit "_mpt_delete_node",deletion_literal+33)]++trie_layers))2(Yh guestFn_mpt_set)with Some k=>k|None=>0 end.
Print set_price.
Print deletion_literal.
Definition root_price:N:=Eval vm_compute in leaf_cost((strlit "mpt_set",set_price)::(strlit "node_hash",YldM)::YldL) (Yh guestFn_mpt_root).
Print root_price.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",root_price);(strlit "mpt_set",set_price);(strlit "node_hash",YldM);(strlit "node_rlp",YldK);(strlit "_mpt_delete_node",deletion_literal+33)].
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y2Z trie_layers.
Proof.
refine(YRa _ _ _ _ _ _ _ Yb1X insert_covered).
refine(YRa _ _ _ _ _ _ _ Yb1Y deletion_covered).
exact(YRa _ _ _ _ _ _ Ykb3 Yb1Z QdqQ.fill_covered).
Qed.
Theorem trie_env_covered:Y2Z(trie_tops++trie_layers).
Proof. exact(Ykb8 _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjq YkK9 set_price.
Proof. refine(Ybn _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1a(proj1 tops_named)). Qed.
Theorem sharp_root:Yjq YkKA root_price.
Proof. refine(Ybn _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1b(proj2 tops_named)). Qed.
End QdrK.
Module QdrL.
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
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr Qdq QzR QlF QAQ QaR QbY.
Import QAR QBw QJ QBd QBM Qdq QyA QBR Qdqx QcL QdqU Qdqy Qdqg Qdqk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qdq Qdr2.
Theorem YldN:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->Y2c replay en Qdr3.Ylcx).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YkLj YkKl)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch& (_&_&_&_&Frames&_)).
exact(Qdr3.root_counts_at_entry input ctxt s0 k D Arch Sites Frames).
Qed.
Definition sharper:=(strlit "htab_set",QdVM.YL2)::(strlit "mpt_set",QdrK.set_price)::(strlit "mpt_root",QdrK.root_price)::cached.
Lemma YldO:Y2Z sharper.
Proof.
refine(YRa _ _ _ _ _ _ _ QdXd.set_declared _).
2:{ unfold Yjq,covered_starts;intros;apply YdP,QdVM.YVW. }
refine(YRa _ _ _ _ _ _ _ _ QdrK.sharp_set).
2:{ vm_compute;reflexivity. }
refine(YRa _ _ _ _ _ _ cached_prices_ok _ QdrK.sharp_root).
vm_compute;reflexivity.
Qed.
Definition frost_witness:=Qdqu.from_base.
Definition state_at n:=low_root_calc n Qdr3.Ylcx rate root_paid(over sharper)frost_witness.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*1048576)) (List.seq 0 257)=true.
Proof. vm_compute;reflexivity. Qed.
End QdrL.
Module QdrM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN QQ.
Open Scope N_scope.
Import QJ.
  Definition ends(r:option(panSem.result 64)):bool:=match r with None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>true|_=>false end.
Definition pair_price:=(option N*N)%type.
Definition within(v:pair_price)(r:option(panSem.result 64))k:Prop:=if ends r then match fst v with Some n=>k<=n|None=>False end else k<=snd v.
Definition pair_at {F}(s:state 64 F)p v:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->within v r k.
  Definition pair_budget {F}(valid:prog 64 ->state 64 F ->Prop)p v:=forall s:state 64 F,valid p s ->mapped s ->pair_at s p v.
Definition YldP {F}(valid:prog 64 ->state 64 F ->Prop):=forall p s q u,mapped s ->valid p s ->child_run p s q u ->valid q u.
Definition pay n(v:pair_price):pair_price:=(option_map(N.add n)(fst v),n+snd v).
Definition follow(v w:pair_price):pair_price:=match fst v with|Some n=>(option_map(N.add n)(fst w),N.max(snd v)(n+snd w))|None=>(None,snd v)end.
  Fixpoint no_exit(p:prog 64):bool:=match p with|Seq a b|If _ a b=>no_exit a&&no_exit b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_exit b|panLang.Return _|panLang.Break|panLang.Continue|While _ _|panLang.Call None _ _=>false|_=>true end.
Definition after(quiet:bool)(v w:pair_price):pair_price:=let o:=follow v w in(match fst o with Some n=>Some n|None=>if quiet then None else fst v end,snd o).
Definition choose(v w:pair_price):pair_price:=(match fst v,fst w with Some a,Some b=>Some(N.max a b)|Some a,None=>Some a|None,o=>o end,N.max(snd v)(snd w)).
  Definition settle(v:pair_price):pair_price:=(fst v,N.max(snd v)(match fst v with Some n=>n|None=>0 end)).
Definition caught(v w:pair_price):pair_price:=choose(settle v)(option_map(N.add(snd v))(fst w),snd v+snd w).
Definition YldQ {A B D}(f:A ->B ->D)(a:option A)(b:option B):option D:=match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.
Section Quote.
Variable marks:prog 64 ->option pair_price.
Variable callee:mlstring ->option pair_price.
Fixpoint pair_quote(p:prog 64):option pair_price:=match marks p with Some v=>Some v|None=>option_map(pay(YF p))(match p with|Dec _ _ _ b=>pair_quote b|Seq a b=>YldQ(after(no_exit a))(pair_quote a)(pair_quote b) |If _ a b=>YldQ choose(pair_quote a)(pair_quote b) |DecCall _ _ f _ b=>YldQ(fun v w=>follow(settle v)w)(callee f)(pair_quote b) |panLang.Call(Some(_,Some(_,(_,b))))f _=>YldQ caught(callee f)(pair_quote b) |panLang.Call _ f _=>option_map settle(callee f) |While _ _=>None|Raise _ _=>Some(None,0) |_=>Some(Some 0,0)end)end.
Fixpoint pair_checks {F}(valid:prog 64 ->state 64 F ->Prop)(p:prog 64):Prop:=match marks p with Some v=>pair_budget valid p v|None=>match p with|Seq a b|If _ a b=>pair_checks valid a/\pair_checks valid b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>pair_checks valid b|_=>True end end.
End Quote.
Definition pair_env {F}(valid:prog 64 ->state 64 F ->Prop)(callee:mlstring ->option pair_price):=forall name args p sh v,FLOOKUP Yi name=Some(args,(p,sh)) ->callee name=Some v ->pair_budget valid p v.
Lemma YldR n v r k:within v r k ->within(pay n v)r(n+k).
Proof. unfold within,pay;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YldS v w r k:ends r=false ->within v r k ->within(follow v w)r k.
Proof. unfold within,follow;intros ->;destruct(fst v);cbn;lia. Qed.
Lemma YldT v w r0 r j h:ends r0=true ->within v r0 j ->within w r h ->within(follow v w)r(j+h).
Proof. unfold within,follow;intros ->;destruct(fst v);[|intros[]];destruct(ends r),(fst w);cbn;lia. Qed.
Lemma YldU q v w r k:within(follow v w)r k ->within(after q v w)r k.
Proof. unfold within,after;destruct(ends r),(fst(follow v w));cbn;tauto. Qed.
Lemma YldV v w r k:ends r=true ->within v r k ->within(after false v w)r k.
Proof. unfold within,after,follow;intros ->;destruct(fst v),(fst w);cbn;try lia;tauto. Qed.
Lemma YldW v w r k:within v r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YldX v w r k:within w r k ->within(choose v w)r k.
Proof. unfold within,choose;destruct(ends r),(fst v),(fst w);cbn;lia. Qed.
Lemma YldY v r k:within v r k ->within(settle v)r k.
Proof. unfold within,settle;destruct(ends r),(fst v);cbn;lia. Qed.
Lemma YldZ v r0 r k:within v r0 k ->ends r=false ->within(settle v)r k.
Proof. unfold within,settle;intros H ->;revert H;destruct(ends r0),(fst v);cbn;lia. Qed.
Lemma Ylda v r0 r k:within v r0 k ->ends r0=true ->ends r=true ->within(settle v)r k.
Proof. unfold within,settle;intros H E1 E2;rewrite E1 in H;rewrite E2;exact H. Qed.
Lemma Yldb v w r k:within(settle v)r k ->within(caught v w)r k.
Proof. exact(YldW _ _ r k). Qed.
Lemma Yldc v w r0 r j h:ends r0=false ->within v r0 j ->within w r h ->within(caught v w)r(j+h).
Proof.
intros E V W;unfold caught;apply YldX;unfold within in*;rewrite E in V;destruct(ends r);cbn[fst snd];[destruct(fst w);cbn;[lia|contradiction]|lia].
Qed.
Lemma Yldd n v r:ends r=false ->within(pay n v)r(n+0).
Proof. unfold within,pay;intros ->;cbn;lia. Qed.
Lemma pay_eq n v r h k:within v r h ->Some(n+h)=Some k ->within(pay n v)r k.
Proof. intros V[= <-];exact(YldR n v r h V). Qed.
Lemma Ylde n v r h k:within v r h ->Some(n+(h+0))=Some k ->within(pay n v)r k.
Proof. rewrite N.add_0_r;exact(pay_eq n v r h k). Qed.
Lemma Yldf n v r k:ends r=false ->Some(n+0)=Some k ->within(pay n v)r k.
Proof. intros B[= <-];exact(Yldd n v r B). Qed.
Ltac fail_case W E:=injection E as<- _;refine(Yldf _ _ _ _ _ W);reflexivity.
Ltac paid_by W:=first[refine(pay_eq _ _ _ _ _ _ W)|refine(Ylde _ _ _ _ _ _ W)].
Local Opaque Yi evaluate source_work.
Lemma Yldg {F} p:no_exit p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(Some r,t) ->ends(Some r)=false.
Proof.
revert p;fix IH 1;intros p N s t r E;destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[no_exit]in N;try discriminate N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:repeat match goal with H:(_&&_)%bool=true|-_=>apply Bool.andb_true_iff in H as[? ?]end.
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity].
- destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u]eqn:B;injection E as ->_;exact(IH _ N _ _ _ B).
- destruct(evaluate(p1,s))as[[z|]u]eqn:L;[injection E as<- _;exact(IH _ H _ _ _ L)|exact(IH _ H0 _ _ _ E)].
- destruct(eval s e)as[[[v]| |]|];try solve[injection E as<- _;reflexivity].
destruct(negb _);[exact(IH _ H _ _ _ E)|exact(IH _ H0 _ _ _ E)].
- destruct kind as[[dst[[tag[key b]]|]]|];try discriminate N.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity];destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|injection E as<- _;reflexivity];destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
all:repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x eqn:? end end;try discriminate E;try solve[injection E as<- _;reflexivity].
all:try exact(IH _ N _ _ _ E).
- destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- _;reflexivity].
destruct(lookup_code _ _ _)as[[body[ls sh1]]|];[|injection E as<- _;reflexivity].
destruct(clock s=?0);[injection E as<- _;reflexivity|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[z|]u]eqn:B;[destruct z|];try solve[injection E as<- _;reflexivity].
destruct(andb _ _);[|injection E as<- _;reflexivity].
destruct(evaluate(p,_))as[z u1]eqn:B1;injection E as ->_;exact(IH _ N _ _ _ B1).
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
- unfold sh_mem_load,sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as<- _;reflexivity.
Qed.
Ltac call_done E W X:=injection E as<- _;paid_by W;rewrite ?N.add_0_r;first[apply Yldb|idtac];first[apply YldY;exact X|refine(YldZ _ _ _ _ X _);reflexivity|refine(Ylda _ _ _ _ X _ _);reflexivity].
Theorem Yldh {F}(valid:prog 64 ->state 64 F ->Prop)marks callee:YldP valid ->pair_env valid callee ->forall p v,pair_checks marks valid p ->pair_quote marks callee p=Some v ->pair_budget valid p v.
Proof.
intros down prices;fix IH 1;intros p v checked Q s V M r t k E good W.
destruct(marks p)as[m0|]eqn:Mk.
{ assert(m0=v)by(destruct p;cbn[pair_quote]in Q;rewrite Mk in Q;congruence);subst m0.
assert(B:pair_budget valid p v)by(destruct p;cbn[pair_checks]in checked;rewrite Mk in checked;exact checked).
exact(B s V M r t k E good W). }
assert(step:forall q u,child_run p s q u ->valid q u)by(intros q u;exact(down p s q u M V)).
pose proof W as full;rewrite YaW in W.
destruct p as[ |y sh e p|vk y e|op y es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[pair_quote]in Q;rewrite Mk in Q;cbn[pair_checks]in checked;rewrite Mk in checked;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[injection Q as<-;cbn in W;injection W as<-;unfold within,pay;cbn;destruct(ends r);lia].
- destruct(pair_quote marks callee p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
destruct(eval s e)as[v|]eqn:Val;[destruct(bool_decide _)eqn:Sh|];try solve[fail_case W E].
rewrite<-?YaW in W.
match type of W with context[source_work _ _ ?entry]=>destruct(YaD YF p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry(step _ _(dec_run _ _ _ _ _ _ Val(proj1(bool_decide_spec _)Sh)))M _ _ j B good J)as X end.
exact(pay_eq _ _ _ _ _ X W).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L good J)as X;paid_by W.
destruct(ends(Some z))eqn:N;[|exact(YldU _ _ _ _ _(YldS _ _ _ _ N X))].
destruct(no_exit p1)eqn:Ne;[pose proof(Yldg _ Ne _ _ _ L);congruence|exact(YldV _ _ _ _ N X)].
+destruct(YaD YF p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s(step _ _(seq_left_run _ _ _))M _ _ _ L ltac:(discriminate)J)as X.
pose proof(IH _ _ right B u(step _ _(seq_right_run _ _ _ _ L))(YI _ _ _ _ L M)_ _ _ E good H)as Y.
paid_by W;exact(YldU _ _ _ _ _(YldT _ _ None _ _ _ eq_refl X Y)).
- destruct checked as[left right];destruct(pair_quote marks callee p1)as[a|]eqn:A,(pair_quote marks callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-;destruct(eval s e)as[[[w]|fs|nm fs]|]eqn:Val;try solve[fail_case W E].
pose proof(step _ _(branch_run _ p1 p2 s w Val))as Branch.
destruct(negb _);rewrite<-?YaW in W;match type of E with evaluate(?q,_)=_=>destruct(YaD YF q s)as[j J];rewrite J in W end;paid_by W; [exact(YldW _ _ _ _(IH _ _ left A s Branch M _ _ _ E good J))|exact(YldX _ _ _ _(IH _ _ right B s Branch M _ _ _ E good J))].
- discriminate Q.
- unfold Yhk in W;destruct(callee f)as[a|]eqn:A;destruct kind as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(pair_quote marks callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E];destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[call_done E W X].
all:try solve[repeat match type of E with context[match ?x with _=>_ end]=>lazymatch x with evaluate _=>fail|_=>destruct x end end;call_done E W X].
destruct(bool_decide(m=tag))eqn:Tag;[destruct(FLOOKUP(eshapes s)m)as[sx|]eqn:Shape;[destruct(bool_decide(shape_of v=sx)&&is_valid_value s Local var v)eqn:Valid|]|];try solve[call_done E W X].
apply bool_decide_spec in Tag;subst m;apply Bool.andb_true_iff in Valid as(Sh&Valid);apply bool_decide_spec in Sh.
match type of W with context[source_work _ h ?entry]=>destruct(YaD YF h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply handler_run;eassumption)mid _ _ _ E good H)as Y end.
paid_by W;exact(Yldc _ _(Some(Exception tag v))_ _ _ eq_refl X Y).
- unfold Yhk in W;destruct(callee f)as[a|]eqn:A,(pair_quote marks callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|fail_case W E];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|fail_case W E].
destruct(andb _ _)eqn:OK;[|fail_case W E];destruct(clock s=?0)eqn:Clock;[injection E as<- _;contradiction|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _=>lazymatch type of L with FLOOKUP _ ?name=_=>assert(Enter:entry_call s name args callee_body(FEMPTY|++list.ZIP(map fst ps,vs))ret)by(exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]])end end;assert(Body:valid callee_body entry)by(eapply step;first[eapply called_run;exact Enter|eapply bound_run;exact Enter]);pose proof(prices _ _ _ _ _ L A entry Body M _ _ _ R ok J)as X;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res as[ | | | |v|m v|ff]|];cbn beta iota in W,E;try contradiction.
all:try solve[injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YldS;[reflexivity|first[apply YldY;exact X|refine(YldZ _ _ _ _ X _);reflexivity]]].
match type of E with context[if ?c then _ else _]=>destruct c eqn:Fit end;[|injection E as<- _;paid_by W;rewrite ?N.add_0_r;apply YldS;[reflexivity|refine(YldZ _ _ _ _ X _);reflexivity]].
apply Bool.andb_true_iff in Fit as(Fit1&Fit2);apply bool_decide_spec in Fit1,Fit2.
match type of W with context[source_work _ p ?entry]=>destruct(YaD YF p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[r1 u1]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry ltac:(eapply step;eapply continuation_run;eassumption)mid _ _ _ T good H)as Y end.
paid_by W;exact(YldT _ _(Some(panSem.Return v))_ _ _ eq_refl(YldY _ _ _ X)Y).
- injection Q as<-;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;fail_case W E.
Qed.
Lemma Yldi {F}root(start:state 64 F):YldP(reached root start).
Proof. intros p s q u _;exact(reached_child root start p s q u). Qed.
  Lemma Yldj {F}root(start:state 64 F)p n:Yb0 root start p n ->pair_budget(reached root start)p(Some n,n).
Proof. intros B s At M r t k E Nt W;pose proof(B s r t k At M E Nt W);unfold within;destruct(ends r);exact H. Qed.
End QdrM.
Module QdrN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtE Qa13.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QbB QfC Qbu Qap QaA QbQ QcL.
Import panProps.
Import QbY QdIq QdKf QdZt.
Import QcT Qbu QdZu.
Import extra.
Import list.
Import QsF QkX QQ QaN QbTR Qdqw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma Yldk:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. Local Transparent Yi. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition clear_cost:N:=Eval vm_compute in YF Ylcj+scan_steps 36 65 32.
Lemma Yldl g n k:YiW g(Some n)=Some k ->k=g+n.
Proof. intros[= <-];reflexivity. Qed.
Lemma Yldm {F}(s:state 64 F):mapped s ->upto s Ylcj clear_cost.
Proof.
intros M r t k E Nt W;change clear_cost with(YF Ylcj+scan_steps 36 65 32).
rewrite YaW in W;unfold Ylcj in W,E;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of W with YiW ?g _=_=>change g with(YF Ylcj)in W end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|apply Yldl in W;subst k;lia].
rewrite(proj1 M)in W,E;unfold lookup_code in W,E;rewrite Yldk in W,E.
destruct(andb _ _)eqn:OK;[|apply Yldl in W;subst k;lia].
destruct(clock s=?0);[apply Yldl in W;subst k;lia|];rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?b,?entry)]=>destruct(evaluate(b,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF b entry)as[j J];rewrite J in W;assert(N0:Ya entry(strlit "n")(n2w 32))end.
{ apply andb_true_iff in OK as(_&OK);unfold Ylcj in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Op _ _))as[a|]in Args;[|discriminate Args].
change(Some[a;ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "dst",a) |+ (strlit "n",ValWord(n2w 32)))(strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity. }
lazymatch type of N0 with Ya ?entry _ _=>pose proof(Yhvf entry(n2w 32)(M:mapped entry)N0 ltac:(vm_compute;reflexivity)_ _ _ R ok J)as X end;change(w2n(n2w 32:word 64))with 32 in X.
destruct res as[[]|];cbn beta iota in W;first[apply(Yldl _(j+0))in W|apply Yldl in W];subst k;lia.
Qed.
Definition Yldn:N:=Eval vm_compute in 1+(plain(Ylce "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(Ylck "f1" Ykdk 32+plain balance_rest))))))).
Definition Yldo:N:=Eval vm_compute in worth(QmH.region_quote(Ylch None(Some Yldn))no_loops(YaN capped_prices)nonce_rest).
Definition Yldp:N:=Eval vm_compute in 1+(plain(Ylce "f0" 8[panLang.Const(n2w 21)])+(YF(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YF(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(Ylck "f0" nonce_step 8+Yldo))))).
Lemma Yldq:Yldn=1+(plain(Ylce "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(Ylck "f1" Ykdk 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl Yldn). Qed.
Lemma Yldr:Yldp=1+(plain(Ylce "f0" 8[panLang.Const(n2w 21)])+(YF(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YF(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(Ylck "f0" nonce_step 8+Yldo))))).
Proof. vm_cast_no_check(eq_refl Yldp). Qed.
Local Opaque quote plain.
Theorem Ylds {F}:@Yb9 F YF(part "f1")Yldn.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite Yldq;fold(upto s(Seq(Ylce "f1" 32[panLang.Const(n2w 22)])(Seq Ylcj(Seq restart(Seq(length_loop "f1" Ykdk)balance_rest))))(1+(plain(Ylce "f1" 32[panLang.Const(n2w 22)])+(1+(clear_cost+(1+(plain restart+(1+(Ylck "f1" Ykdk 32+plain balance_rest))))))))).
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact M]|intros u E;destruct(YkX3 "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply Ylcc;[exact(Yldm s M)|intros u Z].
pose proof(YI _ _ _ _ Z M)as Mu.
pose proof(Ylcf "f1" 32 s u(YeJ(strlit "f1")(Ylcj,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact Mu]|intros v A].
destruct(YcZ _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply Ylcc.
- refine(Ylcg "f1" Ykdk 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(Ylcf "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact(YI _ _ _ _ L Mu)].
Qed.
Lemma Yldt {F}:@Yb9 F YF nonce_rest Yldo.
Proof.
refine(Ylcr None(Some Yldn)nonce_rest Yldo _ _ _).
- assert(R:QmH.marked_regions(Ylch None(Some Yldn))nonce_rest=[(part "f1",Yldn)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact Ylds.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem Yldu {F}:@Yb9 F YF(part "f0")Yldp.
Proof.
intros s r t k M;revert r t k;rewrite Y75.
rewrite Yldr;refine(_:upto s _ _).
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact M]|intros u E;destruct(YkX3 "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply Ylcb;intros v V;cbn[eval]in V;injection V as<-.
apply Ylcb;intros v V;cbn[eval]in V;injection V as<-.
apply Ylcc.
- refine(Ylcg "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(Ylcf "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply Ylca;[exact Yldt|exact(YI _ _ _ _ L M)].
Qed.
  Definition Yldv:prog 64:=match YgFW with Seq g _=>g|_=>panLang.Skip end.
Example rest_shape:YgFW=Seq Yldv(part "f0").
Proof. vm_compute;reflexivity. Qed.
Definition Yldw:N:=Eval vm_compute in 1+(worth(quote Yldv)+Yldp).
Print Yldw.
Theorem rest_price {F}(s:state 64 F):mapped s ->upto s YgFW Yldw.
Proof.
intro M;rewrite rest_shape;assert(P:Yldw=1+(plain Yldv+Yldp))by(vm_compute;reflexivity).
rewrite P.
apply Ylcc;[apply Ylca;[apply quoted,YNA;vm_compute;discriminate|exact M]|intros u E].
apply Ylca;[exact Yldu|exact(YI _ _ _ _ E M)].
Qed.
End QdrN.
Module QdrO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QaO QdP QaZ Q8U Qa0K Qa6.
Import option.
Import QxW Qaj Qa0M QZ8 QUn Qa0e QfC.
Local Opaque Yi evaluate YaAe.
Open Scope N_scope.
  Inductive laid {F}(original t:state 64 F)arr(p:word 64)(size:N):N ->N ->nat ->Prop:= |laid_end i:laid original t arr p size i size O|laid_item i off len enc n:descriptor t arr(n2w i)(p+n2w off)%w len ->YaBJ original(p+n2w off)%w enc len ->off+YaBL enc<=size ->0<w2n len ->off+w2n len<=size ->laid original t arr p size(i+1)(off+w2n len)n ->laid original t arr p size i off(Datatypes.S n).
Lemma Yldx(arr:word 64)i:w2n arr+(i+1)*16<=dimword 64 ->w2n(Yn3 arr(n2w i))=w2n arr+i*16/\w2n(Yn3 arr(n2w i)+n2w 8)%w=w2n arr+i*16+8.
Proof.
intro Space;split.
- rewrite(proj1(YAB arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity.
- rewrite(proj2(YAB arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem Yldy {F} (s t:state 64 F)arr i p off len:code s=Yi ->YaAk s(p+off)%w len ->Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "p")p ->Ya s(strlit "off")off ->evaluate(YaAh,s)=(None,t) ->descriptor t arr(n2w i) (p+off)%w len/\ Ya t(strlit "off") (off+len)%w/\ Ya t(strlit "i") (n2w i+n2w 1)%w/\ globals t=globals s/\ (forall a,a<>Yn3 arr(n2w i) ->a<>(Yn3 arr(n2w i)+n2w 8)%w ->memory t a=memory s a).
Proof.
intros C Read A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked") [Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YaAe,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ya7t _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(YaAj _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(YaAe,?u)]=>set(entry:=u)in*end.
destruct(evaluate(YaAe,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yx in MG;injection MG as Mem Glob.
assert(M:memory entry=memory s)by exact Mem.
assert(G:globals entry=globals s)by exact Glob.
assert(AE:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(IE:Ya entry(strlit "i") (n2w i))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(PE:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(OE:Ya entry(strlit "off")off)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(TE:Ya entry(strlit "total")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaAf _ _ _ _ _ _ _ AE IE PE OE TE W)as(Next&Off&Index&Globals&Other).
split;[exact Next|];unfold Ya;cbn[set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change(memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all:destruct(FLOOKUP(locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
Theorem Yldz {F} (original:state 64 F)p size off n:item_layout original p size off n ->forall(s:state 64 F)arr i count hi,code s=Yi ->YQY original s hi ->w2n p+size<=hi ->hi<dimword 64 ->hi<=w2n arr ->w2n arr+count*16<=dimword 64 ->i+N.of_nat n=count ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w count) ->checks s YaBe(fun t=>laid original t arr p size i off n/\ YQY original t hi/\ globals t=globals s/\ forall j a l,j<i ->descriptor s arr(n2w j)a l ->descriptor t arr(n2w j)a l) (fun _=>False).
Proof.
intro Trace;induction Trace as[|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count hi C Mem End Cap Sep Space Count A P I O N r t E;unfold YaBe in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))=Some(ValWord(if i<? count then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(cbn in Count;lia);reflexivity);rewrite G in E.
- cbn in Count;assert(Eq:i=count)by lia;rewrite<-Eq in E;rewrite N.ltb_irrefl in E;injection E as<- <-;split;[constructor|split;[exact Mem|split;[reflexivity|intros;assumption]]].
- rewrite Nat2N.inj_succ in Count;assert(D:(i<? count)=true)by(apply N.ltb_lt;lia).
rewrite D in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAh,dec_clock s))as[out u]eqn:Step.
pose proof(YaBd YaAh eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as<- <-;exact Logic.I|].
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Addr:w2n(p+n2w off)%w=w2n p+off)by(unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert(Ready:YaAk(dec_clock s) (p+n2w off)%w len)by(apply(YaBf(dec_clock s)_ enc _ C);apply(YaBO original(dec_clock s)hi(p+n2w off)%w enc len Mem Cap ltac:(lia)Seen)).
destruct(Yldy(dec_clock s)u arr i p(n2w off)len C Ready A I P O Step)as(Next&O' &I' &Globals&Other).
assert(Keep:YQY original u hi)by(apply(YaBg original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key YaAh=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Fm;exact(Ybf key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Rows&Final&Gl&Held);split;[|split;[exact Final|split;[exact(eq_trans Gl Globals)|]]].
+exact(laid_item original t arr p size i off len enc n(Held i _ _ ltac:(lia)Next)Seen Head Pos Fit Rows).
+intros j a l Lt Row;apply(Held j a l ltac:(lia));destruct Row as(R1&R2).
destruct(Yldx arr i ltac:(lia))as(V1&V2),(Yldx arr j ltac:(lia))as(V3&V4).
split;(rewrite Other;[first[exact R1|exact R2]|intro Eq;apply(f_equal w2n)in Eq;rewrite ?V1,?V2,?V3,?V4 in Eq;lia..]).
Qed.
End QdrO.
Module QdrP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWO QhP Q52 QfC QxW QZ8 QtE Qaz QGo QUn Qas Qad QQ QU Qax Qa1 QaO QN QT Qep QGj QdrO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").
Lemma Yle0 {F}(original t u:state 64 F)arr p size i off n:laid original t arr p size i off n ->memory u=memory t ->laid original u arr p size i off n.
Proof.
induction 1 as[|i off len enc n D O H P B L IH];intro E;[constructor|].
refine(laid_item original u arr p size i off len enc n _ O H P B(IH E)).
unfold descriptor in*;rewrite E;exact D.
Qed.
Theorem Yle1 {F}(s t:state 64 F)hp fp sp p rem out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count n,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count=N.of_nat n/\ laid(dec_clock s)t hp p(w2n rem)0 0 n/\YQY(dec_clock s)t(w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YbBD s t hp fp sp out Map Arena Ord Run)as(count&Result&CountBound&_).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yh in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&number&counted&u&Args&Look&Check&Allocate& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as<-.
rewrite(proj1 Map)in Look.
destruct(Yclr(dec_clock s)counted hp fp sp p rem pc ls sh number Map Arena Ord Bound Look Check)as(n& -> &Layout&Small).
set(size:=n2w(N.of_nat n):word 64)in*.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QtE.framed s e hp fp sp)by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YaFE _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)as(Mapped&_&Pointer&Below&_).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ybd _ _ _ _ _ _ _ _ Allocate)as(ws&b&l&rt&val&allocated&y&Bytes&Lookup&Alloc&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as<-.
assert(C:code start=Yi)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YAp _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)as(-> &Room&_&_&Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&finish& [= <-] &End& ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq YaBe(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)= (Some(panSem.Return out),finish))in End.
destruct(YdE _ _ _ _ _(YaCp _ YaAh eq_refl)End)as(last&Loop&Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybf array_key YaBe eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybf count_key YaBe eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(Yuw _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YQY(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
destruct Below as(D&B&Low).
pose proof Ord as(_&Up&Floor&_).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yac hp(n2w(w2n size*16))));lia. }
pose proof(Yldz(dec_clock s)p(w2n rem)0 n Layout entry hp 0(N.of_nat n) (w2n p+w2n rem)Code Mem(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own&Kept&_).
exists size,n;split;[exact Result|split;[exact Size|]].
pose proof(YbVU _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
pose proof(f_equal(@memaddrs _ _)Same:memaddrs finish=memaddrs last)as LastDomain.
pose proof(f_equal(@be _ _)Same:be finish=be last)as LastBe.
split;[refine(Yle0 _ last _ hp p _ _ _ _ Own _);exact LastMemory|].
destruct Kept as(K1&K2&K3);split;[exact(eq_trans LastDomain K1)|split;[exact(eq_trans LastBe K2)|]].
intros a In;change(memory finish a=memory(dec_clock s)a);rewrite LastMemory;exact(K3 a In).
Qed.
End QdrP.
Module QdrQ.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QhL Qmb QsF QdIn QdZV QdZq QdZs.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Lemma Yle2 p b:Ykt p 0 b<=b.
Proof. unfold Ykt,YkNS,YOa,Yhb,Yco,wrap in*;lia. Qed.
Lemma Yle3(p n:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n n)) ->k<=count_steps(w2n n).
Proof. pose proof(Yle2(w2n p)(w2n n));unfold count_steps,count_rate;lia. Qed.
Definition Yle4(f n:word 64):N:=if decide(f=n2w 0)then 0 else count_steps(w2n n).
Definition item_paid:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall f a n t w' k,k<=1000+Yle4 f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition Yle5:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall f a n t w' k,k<=1100+Yle4 f n ->kr(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t])w' k|_=>False end.
Definition Yle6:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced,item_paid].
Lemma Yle7 n:Yle4(n2w 0)n=0.
Proof. unfold Yle4;destruct(decide _);congruence. Qed.
Lemma Yle8 n:Yle4(n2w 1)n=count_steps(w2n n).
Proof. unfold Yle4;destruct(decide _)as[E|];[apply(f_equal w2n)in E;vm_compute in E;discriminate E|reflexivity]. Qed.
Section Spans.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem Yle9:spec_ok(strlit "rlp_item")item_paid.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_known eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try solve[apply Hx].
all:try solve[tests;numbers;lia].
all:try solve[apply Hr;first[rewrite Yle7|rewrite Yle8];try match goal with K:_<=count_steps _|-_=>apply Yle3 in K end;lia].
Qed.
Lemma YleA:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition YeNg:specs:=[(strlit "rlp_item",item_paid);(strlit "rlp_fail",fails 10)].
Lemma YleB:@specs_ok F YeNg.
Proof. apply specs_cons;[exact Yle9|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Theorem YleC:spec_ok(strlit "rlp_decode_fully")Yle5.
Proof.
apply(body_ok F YeNg 60 _ _ _ _ _ YleB YleA eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_decode_fully;open_step;unfold YeNg;look;unfold after in*;try solve[apply Hx].
all:match goal with|-context[EL ?i ?l]=>match l with context[_::_::_::?x::_]=>replace(EL i l)with x by reflexivity end end;cbn beta iota.
all:repeat split;intros;try solve[apply Hx].
all:apply Hr;lia.
Qed.
Lemma YleD:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition going(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem YleE:spec_ok(strlit "rlp_list_to_slices")Yle6.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)YleD eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=Ykt _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>apply Yle3 in K;apply(Ye0(going n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|lia]. }
intros l u c(o&i&arr&q& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;lia].
all:match goal with|-context[going ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
  Lemma run_paid f Sp ps body sh(s t:state 64 F)vs v k(Q:panSem.v 64 ->N ->Prop):spec_ok f Sp ->FLOOKUP Yi f=Some(ps,(body,sh)) ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->(forall w,Sp vs w(fun _=>True)(fun v _ k=>Q v k)) ->evaluate(body,s)=(Some(panSem.Return v),t) ->source_work YF body s=Some k ->Q v k.
Proof.
intros Ok D M L Sh H E W.
destruct(Ok _ _ _ D s{|wm:=memory s;wg:=FLOOKUP(globals s)|}vs _ _ M(YEC _ s)L Sh(H _)_ _ _ E ltac:(discriminate)W)as(w' &_&R);exact R.
Qed.
End Spans.
End QdrQ.
Module QdrR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa0M QrT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa0M QrT Qa0a.
Import Qa0a Qa0e Qa0c.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Ltac descend:=cbv beta;lazymatch goal with| |- checks _(panLang.Seq _ _)_ _=>apply Ya82;descend| |- checks _(panLang.If _ _ _)_ _=>apply Ya83;[intros ? ? ?|intro];descend| |- checks _(panLang.Dec _ _ _ _)_ _=>apply Ya87;intros ? ?;descend| |- checks _(panLang.DecCall _ _ _ _ _)_ _=>apply Ya88;intros ? ? ?;descend| |- checks _(panLang.Call _ _ _)_ _=>first[apply Ya85;cbn[set_var set_locals code]in*;congruence|apply YaAm;intros ? ?;descend] | |- checks _ panLang.Skip _ _=>apply Ya84;descend| |- checks _(panLang.Return _)_ _=>apply Ya86;intros result Val end.
Lemma YleF {F}(s:state 64 F)c es f r:eval s(panLang.RStruct(panLang.Const c::es))=Some(panSem.RStruct(ValWord f::r)) ->c=f.
Proof. cbn[eval extra.OPT_MMAP];destruct(extra.OPT_MMAP _ _);[|discriminate];intros[= ->_];reflexivity. Qed.
Lemma YleG {F}(s:state 64 F)e0 e1 e2 e3 f a n t:eval s(panLang.RStruct[e0;e1;e2;e3])=Some(panSem.RStruct[f;a;n;t]) ->eval s e2=Some n.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e0),(eval s e1),(eval s e2),(eval s e3);cbn;try discriminate;intros[= -> -> -> ->];reflexivity.
Qed.
Lemma one_nonzero:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.
Lemma YleH {F}(s:state 64 F)e n:eval s e=Some(ValWord n) ->eval s(panLang.Cmp asm.NotLower(panLang.Const(n2w 55))e)=Some(ValWord(n2w 0)) ->w2n n<=55 ->False.
Proof.
intros V G Le;cbn[eval]in G;rewrite V in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 55:word 64))with 55 in G.
destruct(55<?w2n n)eqn:Q;[apply N.ltb_lt in Q;lia|change(Some(ValWord(n2w 1:word 64))=Some(ValWord(n2w 0)))in G;exact(one_nonzero(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 1 end)G))].
Qed.
Definition YleI b(v:panSem.v 64):Prop:=forall f a n t,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->exists len,YaAv b=Some len/\w2n len<=1+w2n n.
Lemma YleJ {F}(s:state 64 F)p b:code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->checks s(Yh guestFn_rlp_item)(fun _=>False)(YleI b).
Proof.
intros C P Pre;pose proof(YaAz _ _ _ P Pre)as B.
unfold Yh;cbn[guestFn_rlp_item body];descend.
all:intros f a n t ->Tag Small.
all:pose proof(YleF _ _ _ _ _ Val)as Hf;rewrite Tag in Hf;try(destruct(one_nonzero Hf)).
all:clear Hf;pose proof(YleG _ _ _ _ _ _ _ _ _ Val)as Vn;clear Val.
all:short_guards B;unfold YaAv.
all:cbn[word_cmp]in*;repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y)|-_=>injection G as G end;repeat match goal with G:(if _ then n2w 1 else n2w 0) = ?w|- _=>is_var w;subst w end.
all:destruct(b<+n2w 128)%w eqn:C1;try congruence;try destruct(n2w 183<+b)%w eqn:C2;cbn[negb]in*;try congruence.
all:try solve[cbn in Vn;injection Vn as<-;exists(n2w 1);split;[reflexivity|vm_compute;discriminate]].
all:try solve[exfalso;match goal with G:eval ?u(panLang.Cmp _(panLang.Const(n2w 55))_)=_|-_=>exact(YleH u _ _ Vn G Small)end].
all:eexists;split;[reflexivity|].
all:match goal with G:eval _(Op Sub _)=Some ?v|-_=>cbn[eval extra.OPT_MMAP set_var set_locals locals]in G,Vn;rewrite !FLOOKUP_UPDATE in G,Vn;change(Some(ValWord(b-n2w 128)%w)=Some v)in G;injection G as<-;change(Some(ValWord(b-n2w 128)%w)=Some(ValWord n))in Vn;injection Vn as<- end.
all:unfold word_add;rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|];change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Local Transparent Yi.
Lemma item_known:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem YleK {F}(s u:state 64 F)p enc len f a n t v:code s=Yi ->Ya s(strlit "p")p ->YaBJ s p enc len ->evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),u) ->v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord t] ->f=n2w 0 ->w2n n<=55 ->w2n len<=1+w2n n.
Proof.
intros C P Obs E V Tag Small.
destruct enc as[b|b width bs];cbn[YaBJ]in Obs.
- destruct Obs as(Pre&Sh);destruct(YleJ s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&Le);rewrite Sh in S1;injection S1 as<-;exact Le.
- destruct Obs as(Pre&Wd&_);exfalso;destruct(YleJ s p b C P Pre _ _ E f a n t V Tag Small)as(l&S1&_).
unfold YaAv,YaBC in*;repeat match type of S1 with context[if ?c then _ else _]=>destruct c end;congruence.
Qed.
End QdrR.
Module QdrS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ QtE Qa13.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QaZ QfC QaA QcL.
Import panProps.
Import QbY QdIq.
Import extra.
Import list.
Import QsF QQ QaN QaD QbTS QbTR QbTT Qdqw QdrN QHq Qqu QcE QaO QdWR QJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition Y1c {F}(s:state 64 F)f g a n t:=FLOOKUP(locals s)(strlit f)=Some(panSem.RStruct[ValWord g;ValWord a;ValWord n;ValWord t]).
Lemma YleL(g:word 64):(if negb(bool_decide(g=n2w 0))then n2w 1 else n2w 0)=(n2w 0:word 64) ->g=n2w 0.
Proof. destruct(bool_decide(g=n2w 0))eqn:D;[intros _;apply bool_decide_spec in D;exact D|cbn[negb];intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E]. Qed.
Lemma YleM {F}(s u:state 64 F)g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:code s=Yi ->Y1c s "f0" g0 a0 n0 t0 ->Y1c s "f1" g1 a1 n1 t1 ->Y1c s "f2" g2 a2 n2 t2 ->Y1c s "f3" g3 a3 n3 t3 ->evaluate(Yldv,s)=(None,u) ->u=s/\g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0.
Proof.
intros C F0 F1 F2 F3 E.
change Yldv with(panLang.If(Cmp asm.NotEqual(Op asm.Or[RField 0(Var Local(strlit "f0"));RField 0(Var Local(strlit "f1"));RField 0(Var Local(strlit "f2"));RField 0(Var Local(strlit "f3"))])(panLang.Const(n2w 0))) (panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 20)])panLang.Skip:prog 64)in E.
destruct(YeSz _ _ _ _ C E)as(-> &G);split;[reflexivity|].
unfold Y1c in*;cbn[eval extra.OPT_MMAP]in G;rewrite F0,F1,F2,F3 in G.
change(Some(ValWord(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
assert(Z:(if negb(bool_decide(word_or g0(word_or g1(word_or g2(word_or g3(n2w 0))))=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0)by exact(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>n2w 0 end)G).
apply YleL in Z.
apply YaSg in Z as(Z0&Z);apply YaSg in Z as(Z1&Z);apply YaSg in Z as(Z2&Z);apply YaSg in Z as(Z3&_);auto.
Qed.
Lemma YleN {F}(s t:state 64 F)off f absent c g a n x:code s=Yi ->Y1c s f g a n x ->evaluate(YgFa off(strlit f)absent c,s)=(None,t) ->w2n n<=32.
Proof.
intros C Fd E;unfold YgFa in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Vn:eval s(RField 2(Var Local(strlit f)))=Some(ValWord n))by(cbn[eval];rewrite Fd;reflexivity).
assert(G1:w=if bool_decide(n=n2w 0)then n2w 1 else n2w 0).
{ cbn[eval]in G,Vn;rewrite Vn in G;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
exact(eq_sym(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w|_=>w end)G)). }
destruct(bool_decide(n=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst n;vm_compute;discriminate|subst w].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with(negb(bool_decide((n2w 0:word 64)=n2w 0)))in E;rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(?q,s)]=>destruct(evaluate(q,s))as[[r|]u]eqn:Q end;[discriminate E|].
destruct(YeSz _ _ _ _ C Q)as(_&G2).
cbn[eval]in G2,Vn;rewrite Vn in G2;change(Some(ValWord(if negb(bool_decide(n=n2w 32))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(n=n2w 32))eqn:Y;[apply bool_decide_spec in Y;subst n;vm_compute;discriminate|].
pose proof(f_equal(fun v:option(panSem.v 64)=>match v with Some(panSem.Val(Word w))=>w2n w|_=>0 end)G2)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Definition YleO:=map strlit["f1";"f2";"f3"].
Example to_f1:prefix_target(starts "f1")YleO(part "f0")=Some(part "f1").
Proof. vm_compute;reflexivity. Qed.
Example to_f2:prefix_target YgFd(map strlit["f2";"f3"])(part "f1")=Some YgFc.
Proof. vm_compute;reflexivity. Qed.
Example guard_ends:falls_through Yldv=true/\falls_through(Ylce "f0" 8[panLang.Const(n2w 21)])=true/\falls_through(Ylce "f1" 32[panLang.Const(n2w 22)])=true.
Proof. vm_compute;repeat split. Qed.
Lemma YleP {F}(s:state 64 F)f cap g a n x:Y1c s f g a n x ->length_ok f cap s ->w2n n<=cap.
Proof. intros Fd Ok;apply Ok;unfold Ylcd;cbn[eval];rewrite Fd;reflexivity. Qed.
Theorem YleQ {F}(s t:state 64 F)out g0 a0 n0 t0 g1 a1 n1 t1 g2 a2 n2 t2 g3 a3 n3 t3:mapped s ->Y1c s "f0" g0 a0 n0 t0 ->Y1c s "f1" g1 a1 n1 t1 ->Y1c s "f2" g2 a2 n2 t2 ->Y1c s "f3" g3 a3 n3 t3 ->evaluate(YgFW,s)=(Some(panSem.Return out),t) -> (g0=n2w 0/\g1=n2w 0/\g2=n2w 0/\g3=n2w 0) /\w2n n0<=8/\w2n n1<=32/\w2n n2<=32/\w2n n3<=32.
Proof.
intros M F0 F1 F2 F3 E;destruct guard_ends as(E0&E1&E2);rewrite rest_shape in E.
destruct(YaE _ _ _ _ _ E0 E)as(u&Gd&Part0).
destruct(YleM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 M)F0 F1 F2 F3 Gd)as(-> &Tags);split;[exact Tags|].
pose proof Part0 as Sites;rewrite Y75 in Sites.
destruct(YaE _ _ _ _ _ E1 Sites)as(u&L0&_).
destruct(YkX3 "f0" 8 _ s u ltac:(reflexivity)M L0)as(-> &Ok0).
split;[exact(YleP _ _ _ _ _ _ _ F0 Ok0)|].
destruct(Yg9 _ _ _ _ to_f1 _ _ _ _ _(reached_root _ s)Part0)as(v&last&_&Rv&Kv&Part1).
pose proof(QdWR.path_mapped _ _ _ _ M Rv)as Mv.
assert(V1:Y1c v "f1" g1 a1 n1 t1)by(unfold Y1c;rewrite Kv;[exact F1|cbn;auto]).
assert(V2:Y1c v "f2" g2 a2 n2 t2)by(unfold Y1c;rewrite Kv;[exact F2|cbn;auto]).
assert(V3:Y1c v "f3" g3 a3 n3 t3)by(unfold Y1c;rewrite Kv;[exact F3|cbn;auto]).
pose proof Part1 as Sites1;rewrite balance_shape in Sites1.
destruct(YaE _ _ _ _ _ E2 Sites1)as(u&L1&_).
destruct(YkX3 "f1" 32 _ v u ltac:(reflexivity)Mv L1)as(-> &Ok1).
split;[exact(YleP _ _ _ _ _ _ _ V1 Ok1)|].
destruct(Yg9 _ _ _ _ to_f2 _ _ _ _ _(reached_root _ v)Part1)as(z&lz&_&Rz&Kz&Tail).
pose proof(QdWR.path_mapped _ _ _ _ Mv Rz)as Mz.
assert(Z2:Y1c z "f2" g2 a2 n2 t2)by(unfold Y1c;rewrite Kz;[exact V2|cbn;auto]).
assert(Z3:Y1c z "f3" g3 a3 n3 t3)by(unfold Y1c;rewrite Kz;[exact V3|cbn;auto]).
unfold YgFc in Tail.
destruct(YaE(YgFa 40(strlit "f2")(strlit "empty_trie_root")23)_ _ _ _ eq_refl Tail)as(x&D2&Rest).
destruct(YaE(YgFa 48(strlit "f3")(strlit "empty_code_hash")24)_ _ _ _ eq_refl Rest)as(y&D3&_).
split;[exact(YleN _ _ _ _ _ _ _ _ _ _(proj1 Mz)Z2 D2)|].
pose proof(YI _ _ _ _ D2 Mz)as Mx.
refine(YleN x _ _ _ _ _ g3 a3 n3 t3(proj1 Mx)_ D3).
unfold Y1c;rewrite(QaO.Ybf(strlit "f3")(YgFa 40(strlit "f2")(strlit "empty_trie_root")23)eq_refl _ _ _ D2 Logic.I);exact Z3.
Qed.
End QdrS.
