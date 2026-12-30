From Candidate Require Import ProofBatch0003 ProofBatch0007 ProofBatch0000 ProofBatch0036 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0012 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0037 ProofBatch0033 ProofBatch0013 ProofBatch0004 ProofBatch0001 ProofBatch0019 ProofBatch0020 ProofBatch0014 ProofBatch0046 ProofBatch0055 ProofBatch0018 ProofBatch0023 ProofBatch0022 ProofBatch0016 ProofBatch0024 ProofBatch0015 ProofBatch0054 ProofBatch0041 ProofBatch0057 ProofBatch0056 ProofBatch0047 ProofBatch0058 ProofBatch0042 ProofBatch0035 ProofBatch0030 ProofBatch0011 ProofBatch0038 ProofBatch0052 ProofBatch0043 ProofBatch0053 ProofBatch0049 ProofBatch0044 ProofBatch0034 ProofBatch0039 ProofBatch0028 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0031 ProofBatch0025 ProofBatch0032 ProofBatch0051 ProofBatch0040 ProofBatch0021 ProofBatch0050 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From InitE.Baseline Require Submission.

Module SiteEm.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qp4.
Import alist.
Import Qpy Ql5 QpI QnV QkV QJ QbU QZ Qnx.
Import Qrb Qyg QB5 Qah Qbw QbqX QAF QCh Qks.
Import QrH QsP Ql1 Qrf Qdd Qiq QjC Qj5 QlF Qdc.
 
Definition Ybee(f:funname):bool:=negb(bool_decide(f=strlit "extend_memory")).
Definition cm_w2(f:funname):bool:=memb f YbcH.
Example em_mark_table:forallb(fun it=>cm_w2(fst it)||negb(Ybee(fst it))||excludes_site YN0 Ybee(fst(snd(snd it))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YqT f l:memb f l=true ->In f l.
Proof. induction l as[|g l IH];cbn;[discriminate|intros H;apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H;left;exact H|right;exact(IH H)]]. Qed.
Theorem Yeqb {F} root(start e:state 64 F):code start=Yi ->excludes_site YN0 Ybee root=true ->
reached root start YcX e ->YcHh e.
Proof.
intros C X R;destruct(YcP5 cm_w2 root start _ _ R)as[A|(body & e0 & Fc & In)].
- exfalso;pose proof(YhFF YN0 Ybee cm_w2 em_mark_table root start _ _ C X A)as M.
assert(Mk:YN0 YcX=true)by reflexivity;congruence.
- destruct Fc as(p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->).
pose proof(YN _ _ C _ _(Y2I _ _ _ _ _ Ap))as Cs.
pose proof Entry as(vs & _ & L & _);unfold lookup_code in L;rewrite Cs in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Fn;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Yh4V f ps b sh _ e(YqT f YbcH Wf)Fn(Cs:code(set_locals ls(dec_clock s))=Yi)In).
Qed.
End SiteEm.

Module QsI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM QqO Qax QrS.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition pcomp {F}(ev rec:word 64)(x:state 64 F):=placed_at ev x /\YYD ev rec x /\YdS(w2n rec)(globals x).


















Definition bnd2(f:funname):bool:=YcE f||bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "extend_memory_cost2").
Lemma YbQc {F} site f args(x:state 64 F)p ls rt:YJ site f args ->entry_call x f args p ls rt ->
child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
Section CompWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YG ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YN0 Ybee root=true.


End CompWriters.
 
End QsI.

Module Qqo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj QeV Qnv Qrz QrD QrH QsP QhS QgM QqO Qax QrS.
Import Ql1 SiteEm.
Local Opaque Yi guestAst evaluate dispatcher.
 


Definition Yi64:=map strlit["alloc";"memcpy";"u256_to_be32";"heap_release";"to_address_masked";"warm_after_charge";"keccak256";"buffer_read";
"stack_swap_positions";"warm_storage_key";"is_warm_storage_key";"charge_state_gas";"htab_set";"st_be64";"st_be32";"u256_div";"u256_sdiv";
"u256_mod";"u256_smod";"u256_addmod";"u256_mulmod";"log_append";"get_transient_storage";"set_transient_storage";"track_ancestor_access";
"calculate_blob_gas_price";"warm_address";"emit_transfer_log";"get_code";"acct_empty";"set_retdata";"credit_state_gas_refund";"acct_copy";
"modify_state_commit";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"compute_create2_contract_address"].
Definition hk(f:funname):bool:=memb f Yi64.


Definition hcell(ev a:word 64):Prop:=Y9Y ev a \/a=(ev+n2w 16)%w.






Section HeapWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YG ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YN0 Ybee root=true.
Hypothesis HeapRes:forall site f args(x:state 64 F)p ls rt,hk f=true ->YJ site f args ->reached root start site x ->
pcomp ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->YeI p(set_locals ls(dec_clock x))a.




End HeapWriters.
End Qqo.

Module QrL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj QeV Qnv Qrz QrD QrH QsP QhS QgM QqO Qax QrS.
Import Ql1 SiteEm Qqo.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YliW {F}(x:state 64 F)(ev:word 64):=exists base sp cap fp,
Yj x ev 8=panSem.Word base /\Yj x ev 16=panSem.Word sp /\Yj x ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp.
Definition pcore {F}(ev rec:word 64)(x:state 64 F):=YD x ev /\YYD ev rec x /\YliW x ev.










Definition Yhtk:=map strlit["get_account";"get_storage";"ext_code_of";"is_account_alive";"account_deployable";"increment_nonce";
"calculate_delegation_cost";"get_account_optional";"get_storage_original";"set_storage";"move_ether";"account_has_storage"].




Definition hk4(f:funname):bool:=hk f||memb f Yhtk.




Definition bnd4(f:funname):bool:=bnd2 f||hk4 f.
Section CoreWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YG ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YN0 Ybee root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YJ site f args ->reached root start site x ->YdS(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YJ site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->YeI p(set_locals ls(dec_clock x))a.




End CoreWriters.
End QrL.

Module QrM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import Qbe Qmw QpI.
Import PlacedSites HandlerFam3 Ql1 SiteEm QjF QbV Qax.
Local Opaque Yi guestAst evaluate dispatcher.
 












Definition ROj(j:nat)(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader j)p.
Lemma reader_entry {F}(i:nat)f(s:state 64 F)args body ls rt:code s=Yi ->entry_call s f args body ls rt ->
arithmetic_reader(S i)f=true ->ROj i body=true.
Proof.
intros C(vs & _ & L & _)Q;cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yi f)as[[args0[b rt0]]|]eqn:D in Q;[|discriminate Q].
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact Q.
Qed.






 
End QrM.

Module Qrt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qag Qcv Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QbWO Qam Qbp.
Import Qer QeL Qd1 Qdf Qf2 Qbe QpI Qmw.
 
Definition checked2(SLp:prog 64->bool)(allow:funname->bool):=YeM(fun q=>RO q||SLp q)(YDL allow).
Fixpoint effect_function2(SLp:prog 64->bool)(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP Yi f with Some(_,(body,_))=>checked2 SLp(effect_function2 SLp boundary n)body|None=>false end end.
Local Opaque arithmetic_reader Yi guestAst evaluate.
Section Yeqa.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis M:mapped start.
Variable SLp:prog 64->bool.
Hypothesis SLP:forall p,SLp p=true ->YdX root start P p.
Hypothesis SLnc:forall p(s:state 64 F)q u,SLp p=true ->~child_run p s q u.
Lemma Ygid p:RO p||SLp p=true ->YdX root start(Lift start P)p.
Proof using Type*.
intros Lf x r t At L E Flow;apply orb_true_iff in Lf as[Ro|Sl].
- apply(YXV start P x t);[exact(Ydf _(YbP 5)p Ro x t r(YN _ _(proj1 M)_ _ At)E)|exact L].
- pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Px:P x)by(apply(YcV7 start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(SLP p Sl x r t At Px E Flow)as Pt.
exists t;split;[exact Pt|];pose proof(YP _ _ _ _ E Mx)as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma inv2 n:forall site f args,YDL(effect_function2 SLp boundary n)f=true ->YJ site f args ->
YcC root start(Lift start P)site f args.
Proof using Type*.
induction n as[|m IH];intros site f args Allowed Here x b ls rt r t At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx;
apply orb_true_iff in Allowed as[Read|Write].
1,3:destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;
apply(YXV start P x t);[exact(YbP 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
all:destruct(boundary f)eqn:Bf.
1,3:assert(Px:P x)by(apply(YcV7 start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]);
pose proof(writers site f args Bf Here x b ls rt r t At Px Enter E Flow)as Pt;
exists t;split;[exact Pt|];pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt;
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
- cbn[effect_function2]in Write;rewrite Bf in Write;discriminate Write.
- cbn[effect_function2]in Write;rewrite Bf in Write.
destruct(FLOOKUP Yi f)as[[params[body sh]]|]eqn:Fn in Write;[|discriminate Write].
pose proof Enter as(vs & _ & Lk & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lk)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
refine(YxF root start(Lift start P)(YXV start P)_ _ Ygid IH body Write _ r t Inside(YXV start P x _ eq_refl L)E _).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Lemma Ygif n p:checked2 SLp(effect_function2 SLp boundary n)p=true ->YdX root start(Lift start P)p.
Proof using Type*. intro Check;exact(YxF root start(Lift start P)(YXV start P)_ _ Ygid(inv2 n)p Check). Qed.
Definition ck2(n:nat)(q:prog 64):=checked2 SLp(effect_function2 SLp boundary n)q=true \/RO q=true.
Lemma Yh13 n p(s:state 64 F)q u:checked2 SLp(effect_function2 SLp boundary n)p=true ->RO p=false ->SLp p=false ->child_run p s q u ->
~YaG0(eff_B boundary)p s q u ->reached root start p s ->Lift start P s ->(exists m,ck2 m q) /\Lift start P u.
Proof using Type*.
intros Ck Ro Sl Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked2 in Ck;destruct Edge;cbn[YeM]in Ck;rewrite Ro,Sl in Ck;cbn[orb]in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(YXV start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(Ygif n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold YDL in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YcYU boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YcYU boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YXV start P _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(YXV start P _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold YDL in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YcYT boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YcYT boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YXV start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(YXV start P _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfQ p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(Ygif n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(YXV start P _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(YXV start P u _ eq_refl(inv2 n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem Yeqa q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->
Lift start P x /\exists n,ck2 n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(Ygig start P Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(Y2I _ _ _ _ _ R)as At;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(YgXQ root start P transfer boundary writers M p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(SLp p)eqn:Sl;[exfalso;exact(SLnc p s q u Sl Edge)|].
destruct(Yh13 n p s q u Ck Ro Sl Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites2_P q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y2I _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(YcV7 start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(Yeqa q x Ck0 Ps R))].
Qed.
End Yeqa.
End Qrt.

Module CoreSites2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qrl Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj QeV Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc.
Import alignment.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition SL(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true |Assign Global k _=>negb(pkey k) |_=>false end.






Section CoreSites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis StoreRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.


Hypothesis Fr:YG ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YN0 Ybee root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YJ site f args ->reached root start site x ->YdS(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YJ site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->YeI p(set_locals ls(dec_clock x))a.


End CoreSites2.
End CoreSites2.

Module CoreSites3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qrl Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj QeV Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV.
Import alignment.
Import lemmas.
Local Opaque Yi guestAst evaluate dispatcher.
 








Lemma Yf57(ev a:word 64):hcell ev a ->exists j,a=(ev+n2w j)%w /\(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232).
Proof.
intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;tauto.
Qed.
Lemma Yi7u(ev:word 64)j k ws:YG ev ->(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232) ->
(k+8*N.of_nat(length ws)<=8 \/(48<=k /\k+8*N.of_nat(length ws)<=232) \/(240<=k /\k+8*N.of_nat(length ws)<=280)) ->
misses_words(ev+n2w j)%w(ev+n2w k)%w ws.
Proof.
intros R J;destruct(YsU ev R)as(Hi & Lo);change scratchEnd with 2965299200 in Hi.
revert k;induction ws as[|w ws IH];intros k Fit;[exact I|].
cbn[misses_words length]in *;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.


Section CoreSites3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Dd:decls_good Yclc root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Gd:Yuq Yclc start.
Hypothesis Es:YJK start.
Hypothesis Fr:YG ev.
Hypothesis RawRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->Yi5 de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.


Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YN0 Ybee root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YJ site f args ->reached root start site x ->YdS(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YJ site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->YeI p(set_locals ls(dec_clock x))a.


End CoreSites3.
End CoreSites3.

Module QgF.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Definition Y52(p:prog 64):=match p with
| Seq Skip(DecCall k _ f[Const n]_) => bool_decide(k=strlit "out") && bool_decide(f=strlit "alloc") && bool_decide(n=n2w 96)
| _ => false end.
Definition Yvo:=outside_names(map strlit
["process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example block_output_dominates_messages:
forallb(cut_entry Yid Y52 Yvo)(functions guestAst)=true /\
Ye0 Yid Y52 Yvo QG.entry_call=true /\
Ye0 Yid Y52 Yvo Ybe=false /\
YeS Yid QG.entry_call=[Yaq] /\
forallb(YaE Y52 Qct.writer_family)(functions guestAst)=true /\
YBT YrY=true /\Y52 Ybe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Parameters.
Import QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qah Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi.
Open Scope N_scope.
Definition YnH:=outside_names(map strlit
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example block_output_name_checked:
forallb(Qah.entry_ok(strlit "bo")YnH)(functions guestAst)=true /\
keeps_key(strlit "bo")YnH YrY=true /\
excludes_site Y52 Qct.writer_family YtI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YMV f:=bool_decide(f=strlit "memzero") || bool_decide(f=strlit "trap_with").
Example clear_excludes_message:
forallb(YaE Y52 YMV)(functions guestAst)=true /\
excludes_site Y52 YMV YpV=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YaTy {F} mark site(start en:state 64 F)lower :
(forallb(cut_entry Yid mark Yvo)(functions guestAst)=true /\
Ye0 Yid mark Yvo QG.entry_call=true /\
Ye0 Yid mark Yvo site=false /\
forallb(YaE mark Qct.writer_family)(functions guestAst)=true /\
excludes_site mark Qct.writer_family YtI=true /\
forallb(YaE mark YMV)(functions guestAst)=true /\excludes_site mark YMV YpV=true /\
mark Yaq=false /\mark(Seq YpV YrY)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start site en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q & s & K & At & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq YtI(Seq YpV YrY))s site en)in Path.
change(mark(Seq YtI(Seq YpV YrY))=false)in NoInit.
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaT _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya5 _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaT _ _ T _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtI,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space)end.
match goal with Run:evaluate(YpV,_)=(None,_) |- _ =>
pose proof(Ybpg _ _ bo(Ye5 _ _ _ _(proj1 Ms)Edge)B
(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yaa bo(n2w 88)));lia)Run)as G end.
pose proof(Ye5 _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
assert(Floor:YjF(Ykk(w2n bo+88))t).
{ exists(Yaa bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space(proj1(proj2 Oa)))]. }
destruct(Yo8 _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp & Heap & Lo).
exists bo,hp;split;[|exact(conj Heap Lo)].
rewrite(proj2(Yam _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.

Theorem YedI {F} (start en:state 64 F)lower :
mapped start -> base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Ybe en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n Yy.
Proof.
apply(YaTy Y52 Ybe start en lower).
destruct block_output_dominates_messages as(A & B & D & _ & F0 & _ & Hit).
destruct clear_excludes_message as(G & H);destruct block_output_name_checked as(_ & _ & X).
repeat split;assumption || reflexivity.
Qed.
End QgF.

Module QCb.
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
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Import Qae QBn QbK QBt QvL Qai QbG Qww Qs1 QfO Qtg.
Definition YckF(p:prog 64):=match p with
|Dec _ _ _(Dec _ _ _(Seq(Call(Some(_,Some(_,(_,Call _ f[Const n]))))g _)_))=>
bool_decide(f=strlit "mpt_fail") && bool_decide(n=n2w 20) && bool_decide(g=strlit "rlp_decode_fully")
|_=>false end.
Definition YdqX f:=bool_decide(f=strlit "decode_account_from_leaf").
Example checked_decoder_header:
forallb(YqF YckF YdqX)(functions guestAst)=true /\
forallb(YaE(YhI YckF(fun _=>false))(fun _=>true))(functions guestAst)=true /\YckF decoder_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QCb.

Module QCi.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Import QhV Qan Qf1 Qpq Qaa.
Theorem YlSm {F}(start wrapper:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybe wrapper ->
Yo wrapper base ->
w2n YF<=w2n base /\forall p st,reached Ybe wrapper p st ->
YbY st Yc3 Yc2 YF.
Proof.
intros M Base Path Hp.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry Ybe wrapper)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YecQ Yf2 _ entry wrapper(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YecQ Ymg _ a wrapper(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YecQ YmB _ b wrapper(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
assert(Floor:YaG(w2n YF)(globals wrapper)).
{ refine(Ym0 YC9 c(w2n YF)(proj1 Mc)_ YaPt
(proj2(proj2(proj2(proj2 nibble_key_checked))))Marks Pure
(Y8z entry a b c M0 Base Mem Sha Sponge)Ybe wrapper T3 eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Floor as(q & Q & Low & High);unfold Yo in Hp;rewrite Hp in Q;injection Q as <-.
split;[exact Low|intros p st Visit].
exact(Yaaj entry a b c M0 Base Mem Sha Sponge p st(Yn _ _ _ _ _ _ T3 Visit)).
Qed.
End QCi.

Module QBp.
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
Import QT QN QJ Qaf Qao Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ Qbt QU QaL Qg0 QaU QbB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Ycbu(p:prog 64):=match p with
|Dec k One(Var Global g) (Seq _ _) =>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st")
|_=>false end.
Definition Ydaj f:=bool_decide(f=strlit "keccak256").
Example sponge_entry_checks:
forallb(YqF Ycbu Ydaj)(functions guestAst)=true /\
forallb(YaE(YhI Ycbu(fun _=>false))(fun _=>true))(functions guestAst)=true /\Ycbu Yt1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Opaque hash_tail.
End QBp.

Module QBK.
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
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Definition YdHv(p:prog 64):=match p with
|Dec i One _(Seq(While _(Dec k One _ _)) (Seq(While _ _)_)) =>
bool_decide(i=strlit "i") && bool_decide(k=strlit "b0")
|_=>false end.
Definition YeLc f:=bool_decide(f=strlit "key_to_nibbles").
Example deploy_nibble_origin:
forallb(YqF YdHv YeLc)(functions guestAst)=true /\
forallb(YaE(YhI YdHv(fun _=>false))(fun _=>true))(functions guestAst)=true /\YdHv nib=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QBK.

Module Qqz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QbY Qlb.
Import Qf1 Qef.
Import QBu QbR QgF Qbk QaU QcG Qd8 Qct QaS QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qah Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi.
Local Opaque guestAst Yi Ybe.
 
Example output_record_floor_checks:
forallb(YaE Yid YIr)(functions guestAst)=true /\
forallb(YaE Yid Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YaTr {F} a b(s dest:state 64 F)p:
code s=Yi ->Yid(Seq a b)=false ->excludes_site Yid YIr a=true ->Yid p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 output_record_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YdJL {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Yid p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YaTr Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YaTr Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YaTr YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF)Cc _ Yid(proj2 output_record_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
Theorem YdjU {F} mark site(start en:state 64 F)lower :
(forallb(cut_entry Yid mark Yvo)(functions guestAst)=true /\
Ye0 Yid mark Yvo QG.entry_call=true /\
Ye0 Yid mark Yvo site=false /\
forallb(YaE mark Qct.writer_family)(functions guestAst)=true /\
excludes_site mark Qct.writer_family YtI=true /\
forallb(YaE mark YMV)(functions guestAst)=true /\excludes_site mark YMV YpV=true /\
mark Yaq=false /\mark(Seq YpV YrY)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start site en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n YF<=w2n bo /\w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q & s & K & At & Path).
pose proof(Yc9 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
assert(Low:w2n YF<=w2n bo).
{ destruct(YdJL start s Yaq M Base eq_refl At)as(h & H & L & _).
rewrite(proj1 Ps)in H;injection H as <-;exact L. }
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq YtI(Seq YpV YrY))s site en)in Path.
change(mark(Seq YtI(Seq YpV YrY))=false)in NoInit.
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaT _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya5 _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaT _ _ T _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtI,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space)end.
match goal with Run:evaluate(YpV,_)=(None,_) |- _ =>
pose proof(Ybpg _ _ bo(Ye5 _ _ _ _(proj1 Ms)Edge)B
(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yaa bo(n2w 88)));lia)Run)as G end.
pose proof(Ye5 _ _ _ _(Ye5 _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
assert(Floor:YjF(Ykk(w2n bo+88))t).
{ exists(Yaa bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space(proj1(proj2 Oa)))]. }
destruct(Yo8 _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp & Heap & Lo).
exists bo,hp;split;[|split;[exact Heap|split;[exact Low|exact Lo]]].
rewrite(proj2(Yam _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qqz.

Module QCG.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 Qs0 QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt Qaf.
Import QhV Qez Qba Qbk QaU Qqz QcG Qby QgF Qdg QcI QcL Qai QjZ Qjm Qd8 Qan Qaw QbR Qas7 Qae QQ Qa8 QaW Qab Qbz QaN Qbi QbP Qaa.
Local Opaque guestAst.
 
Example output_workspace_checks:
List.forallb(YaE Yid YFF)(functions guestAst)=true /\
keeps_key YaD YsQ Yaq=true /\keeps_key sk_key Ydm Yaq=true /\
forallb(cut_entry Yd6 Yid YLF)(functions guestAst)=true /\
Ye0 Yd6 Yid YLF QG.entry_call=true /\
Ye0 Yd6 Yid YLF Yaq=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcIK {F} a b(s u:state 64 F):code s=Yi ->
Yid(Seq a b)=false ->excludes_site Yid YFF a=true ->
reached(Seq a b)s Yaq u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yaq u.
Proof.
intros C Off Clean Path;assert(Mark:Yid Yaq=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 output_workspace_checks)_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YjX4 {F}(start u:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yaq u ->Yo u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached Yaq u p st ->
FLOOKUP(globals st)YaD=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry Yaq u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIK Yf2 _ entry u(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YcIK Ymg _ a u(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcIK YmB _ b u(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcIK mpt_ssz_start _ c u(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YcIK YBP _ d u(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals e)).
{ destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcpE(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:YjF(Ykk(w2n buf+64))u).
{ refine(Ym0 YDO e(w2n buf+64)Ce _ Yid(proj2 output_record_floor_checks)Marks Writes Floor Yaq u T5 eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold Yo in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yam _ _ Closed _ _ _ _(YN _ _(proj1 M)_ _ Path) (proj1(proj2 output_workspace_checks))Visit)).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Theorem YjYq {F}(start u:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yaq u ->Yo u base ->
exists key,w2n key+64<=w2n base /\forall p st,reached Yaq u p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key).
Proof.
intros M Base Path Hp;destruct output_workspace_checks as(_ & _ & Keep & Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Path)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcUj start st M Base Reach)as(key & Buf & Floor).
destruct initialized_tail_checked as(_ & Checked & _ & _ & Stable & Table & _).
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(Yo8 Yid _ st u Yaq(w2n key+64) (proj2 output_record_floor_checks)C Checked Floor Sub eq_refl)
as(hp & Heap & Lo & _).
unfold Yo in Hp;rewrite Hp in Heap;injection Heap as <-.
exists key;split;[exact Lo|intros p s Visit].
rewrite(proj2(Yam _ _ Table _ _ _ _(YN _ _(proj1 M)_ _ Path)Keep Visit)).
rewrite(proj2(Yam _ _ Table _ _ _ _ C Stable Sub));exact Buf.
Qed.
End QCG.

Module QFi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qac QJ QT QN Qaf Qfo Qei Qc7 QU QQ Qab QZ QaP Qao.
Open Scope N_scope.
 
Section OutFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,reached root start p st ->YJ p f args ->allow f args=true ->
Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Definition YaXw:=strlit "out".
Fixpoint out_checked(p:prog 64):bool:=match p with
|Skip|panLang.Return _=>true
|Assign Local k _=>negb(bool_decide(k=YaXw))
|Seq p q|If _ p q=>out_checked p && out_checked q
|Dec k _ _ b=>negb(bool_decide(k=YaXw)) && out_checked b
|DecCall k _ f args b=>negb(bool_decide(k=YaXw)) && allow f args && out_checked b
|Call None f args|Call(Some(None,None))f args=>allow f args
|Call(Some(Some(Local,k),None))f args=>negb(bool_decide(k=YaXw)) && allow f args
|panLang.Store(Op asm.Add[Var Local k;Const c])_=>bool_decide(k=YaXw) && (w2n c<=?88)
|_=>false end.
Lemma YdHf(k:mlstring):negb(bool_decide(k=YaXw))=true ->k<>YaXw.
Proof. intros K E;apply negb_true_iff in K;rewrite(proj2(bool_decide_spec(k=YaXw))E)in K;discriminate K. Qed.
Definition YeNJ(s:state 64 F):=Ya s YaXw o /\memory s a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as <- <- end;split;[cbn[memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].




End OutFrame.
End QFi.

Module QanT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qfo Qei Qbe Qcv Qac Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbSZ(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Lemma Yf3K {F} root(start:state 64 F)frame p:YbSZ p=true ->
YEH root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try discriminate 1;destruct v;try discriminate 1;intros _ s t r At E Good Live.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;exact Live.
Qed.
Section Effects.
Variable writer:funname->bool.
Fixpoint frame_call(fuel:nat)(f:funname):bool:=
writer f || bool_decide(f=strlit "trap_with") || arithmetic_reader 8 f ||
match fuel with O=>false|S d=>match FLOOKUP Yi f with
|Some(_, (b,_))=>checked_frame_control YbSZ(frame_call d)b|None=>false end end.
Lemma YiPE {F} root(start:state 64 F)frame:
code start=Yi ->let P:=fun u:state 64 F=>holds frame(memory u)in
YwI root start P writer ->forall depth,YwI root start P(frame_call depth).
Proof.
intros C P Writers depth;induction depth as[|d IH];intros f vs b ls rt Q L s t v At Run Before.
all:cbn[frame_call]in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[[W|Trap]|Pure]|Sub].
all:try solve[apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite YLJ in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exfalso;exact(YNE s t v Run)].
all:try exact(Writers f vs b ls rt W L s t v At Run Before).
all:try solve[pose proof(YbP 8 f Pure vs b ls rt L s t _(YN _ _ C _ _ At)Run)as Eq;
injection Eq as Mem _;change(holds frame(memory t));rewrite Mem;exact Before].
- discriminate Sub.
- destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Look in Sub;[|discriminate Sub].
unfold lookup_code in L;rewrite Look in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YKw root start P C YbSZ(frame_call d)IH
(Yf3K root start frame)body Sub s t _ At Run Logic.I Before).
Qed.
End Effects.
Lemma Ybo5 {F} root(start:state 64 F)frame writer depth body:
code start=Yi ->YwI root start(fun s=>holds frame(memory s))writer ->
checked_frame_control YbSZ(frame_call writer depth)body=true ->
forall s t rv,reached root start body s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Leaves Q s t rv At Run Live.
exact(YKw root start(fun s=>holds frame(memory s))C YbSZ
_(YiPE writer root start frame C Leaves depth) (Yf3K root start frame)
body Q s t _ At Run Logic.I Live).
Qed.
End QanT.

Module Qana.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Definition YbaH:=strlit "tx_frame_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YhkP k sh e:=match sh with One=>bool_decide(k=YbaH) && YbKT e output_scratch|_=>false end.
Definition tx_guard(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YbaH) && bool_decide(w=n2w 0)|_=>false end.
Lemma YlD7 e:tx_guard e=true ->e=YaXl YbaH.
Proof.
unfold tx_guard;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive tx_phase:=unseen|captured|guarded.
Definition capture_phase k sh e:=if YhkP k sh e then captured else unseen.
Definition guard_phase phase e:=match phase with captured=>if tx_guard e then guarded else unseen|_=>unseen end.
Definition YffX phase f(args:list(exp 64)):=match args with[Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=YbaH)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint tx_checked phase(p:prog 64):=match p with
|Dec k sh e q=>tx_checked(capture_phase k sh e)q
|If g a b=>tx_checked(guard_phase phase g)a &&tx_checked unseen b
|Seq a b=>tx_checked phase a &&tx_checked unseen b
|While _ q=>tx_checked unseen q
|DecCall _ _ f args q=>YffX phase f args &&tx_checked unseen q
|panLang.Call(Some(_,Some(_,(_,q))))f args=>YffX phase f args &&tx_checked unseen q
|panLang.Call _ f args=>YffX phase f args
|_=>true end.
Definition YlD2(d:funname*(list(varname*shape)*(prog 64*shape))):=tx_checked unseen(fst(snd(snd d))).
Example all_tx_releases_guarded:forallb YlD2(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YhkQ {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->tx_checked unseen b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_tx_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Definition Yd3e {F} phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w,Ya s(strlit "out")out /\Ya s YbaH w /\Yj s out 80=panSem.Word w /\(phase=guarded ->w<>n2w 0)end.
Lemma YhVr {F} k sh e(s:state 64 F)v:
eval s e=Some v ->sh=shape_of v ->Yd3e(capture_phase k sh e)(set_var k v s).
Proof.
intros V Sh;unfold capture_phase;destruct(YhkP k sh e)eqn:Q;[|exact I].
destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key & ReadExpr);apply bool_decide_spec in Key;apply YcZJ in ReadExpr;subst k e.
destruct(Ye4 v(eq_sym Sh))as(w & ->);destruct(YJb _ _ _ _ V)as(out & O & Cell).
exists out,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
Qed.
Lemma YlEp {F} phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
Yd3e phase s ->Yd3e(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out & mark & O & M & Cell & _).
unfold guard_phase;destruct(tx_guard g)eqn:Q;[|exact I]. apply YlD7 in Q;subst g.
exists out,mark;split;[exact O|split;[exact M|split;[exact Cell|intros _ Z;subst mark]]].
cbn[YaXl eval]in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem YlEn {F} (start s:state 64 F)p:code start=Yi ->reached QG.entry_call start p s ->
exists phase,tx_checked phase p=true /\Yd3e phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase & Check & Ob);pose proof(YN _ _ C _ _ Site)as Code;destruct H;cbn[tx_checked]in Check.
+ exists(capture_phase x sh e);split;[exact Check|eapply YhVr;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ apply andb_true_iff in Check as(A & B);destruct(negb _)eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(YlEp _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(YhkQ s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(YhkQ s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
Theorem YiYY {F} (start s:state 64 F)scratch frame:
code start=Yi ->reached QG.entry_call start(Y0g(strlit "scratch_release")(Yabx transaction_pair))s ->
pair_words transaction_pair s scratch frame ->scratch<>n2w 0 /\exists out,Ya s(strlit "out")out /\Yj s out 80=panSem.Word scratch /\Yj s out 88=panSem.Word frame.
Proof.
intros C Site(M & out & O & Fm);destruct(YlEn start s _ C Site)as(phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as(p & mark & P & K & Cell & NZ).
unfold Ya in M,O,P,K;change(FLOOKUP(locals s)YbaH=Some(ValWord scratch))in M;rewrite M in K;injection K as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out;auto].
Qed.
End Qana.

Module Q4I.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QbJ QbB Qch QaU Qana QbG.
Definition Ybl8(p:prog 64):=match p with panLang.Call _ f[Var Local k]=>bool_decide(f=strlit "scratch_release" /\k=YbaH)|_=>false end.
Definition Yddy mark:=List.hd panLang.Skip(YeS(Yi6 mark)QG.entry_call).
Definition Yd3f:=Yddy Ybl8.
Definition Yd29:=Yddy(Yi6 Ybl8).
Definition Yd3d:=Yddy(Yi6(Yi6 Ybl8)).
Definition Yd26:=Yddy(Yi6(Yi6(Yi6 Ybl8))).
Definition Yaie:=Yddy(Yi6(Yi6(Yi6(Yi6 Ybl8)))).
Import Qbt QhG Qam QbM7.
Example transaction_restore_ancestry:
Ypz Ybl8 Yd3f /\Ypz(Yi6 Ybl8)Yd29 /\
Ypz(Yi6(Yi6 Ybl8))Yd3d /\
Ypz(Yi6(Yi6(Yi6 Ybl8)))Yd26 /\
Ypz(Yi6(Yi6(Yi6(Yi6 Ybl8))))Yaie.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_restore_shapes:
Yd3f=Seq(YahH transaction_pair)(Ya4t transaction_pair) /\
Yd29=If(YaXl YbaH)Yd3f panLang.Skip /\
Yd3d=Seq Yd29(panLang.Return(panLang.Const(n2w 0))) /\
Yd26=Dec YbaH One Qana.output_scratch Yd3d /\
Yaie=Seq Ybk Yd26.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi Yd3f Yd29 Yd3d Yd26 Yaie.
Theorem YlBh {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start(YahH transaction_pair)s ->
exists before capture mark,reached QG.entry_call start Yaie before /\
evaluate(Ybk,before)=(None,capture) /\
eval capture Qana.output_scratch=Some mark /\s=set_var YbaH mark capture.
Proof.
intros C At;destruct transaction_restore_ancestry as(A & B & D & E & G).
destruct(Yks _ _ _ _ _ A C At eq_refl)as(a & Ra & Ea).
destruct(Yks _ _ _ _ _ B C Ra eq_refl)as(b & Rb & Eb).
destruct(Yks _ _ _ _ _ D C Rb eq_refl)as(c & Rc & Ec).
destruct(Yks _ _ _ _ _ E C Rc eq_refl)as(d & Rd & Ed).
destruct(Yks _ _ _ _ _ G C Rd eq_refl)as(g & Rg & Eg).
destruct transaction_restore_shapes as(Pair & Guard & Tail & Capture & Merge).
rewrite Pair in Ea;destruct(seq_child_cases _ _ _ _ _ Ea)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
rewrite Guard in Eb;pose proof(Yfw2 _ _ _ _ _ _ Eb)as Same;subst a.
rewrite Tail in Ec;destruct(seq_child_cases _ _ _ _ _ Ec)as[(_ & ->)|(Bad & _)];[|rewrite Guard in Bad;discriminate Bad].
rewrite Capture in Ed;destruct(YemD _ _ _ _ _ _ Ed)as(v & Read & ->).
rewrite Merge in Eg;destruct(seq_child_cases _ _ _ _ _ Eg)as[(Bad & _)|(_ & Call)];[rewrite Capture in Bad;discriminate Bad|].
exists g,d,v;auto.
Qed.
End Q4I.

Module QAc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QbJ QbB Qch QaU Qana QbG.
Import Qbt QeM Q4I Qdy Qa8 Qax QcR Qd8 QeZ Qbl.
Definition Yxc(f:mlstring):=negb(existsb(fun k=>bool_decide(f=k))(map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"])).
Definition YH8(p:prog 64):=match p with Seq(panLang.Call _ f[])(Dec key _ _ _)=>bool_decide(f=strlit "incorporate_tx_into_block" /\key=YbaH)|_=>false end.
Example system_out_excludes_transaction:
forallb(YaE YH8 Yxc)(functions guestAst)=true /\
excludes_site YH8 Yxc Yapu=true /\
YH8 Yaie=true /\Yg0=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Yapu.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YeS guestAst Yi Yg0 Yex Yaie Yapu.
Definition Ydkr(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ylsu:Ydkr Yg0=Yapu.
Proof. exact(f_equal Ydkr(proj2(proj2(proj2 system_out_excludes_transaction)))). Qed.
End QAc.

Module QjH.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Definition YbZ:=before_mark YH8 Yex.
Example receipt_spine_checked:checked_spine YH8 Yxc Yex=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgOI:=map strlit["min";"max";"fee_mul";"u256_sub";"htab_item"].
Definition YWy f:=existsb(fun k=>bool_decide(f=k))YgOI.

Example receipt_readers_checked:forallb(arithmetic_reader 6)YgOI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Y8M {F}:@read_env F YWy.
Proof.
intros f R;apply(YbP 6);unfold YWy in R;apply existsb_exists in R as(k & In & E).
apply bool_decide_spec in E;subst k;pose proof receipt_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition YQW f:=bool_decide(f=strlit "udiv_small5").
Definition YVQ f:=existsb(fun k=>bool_decide(f=k))(map strlit["udiv_small5";"udiv";"udivmod";"trap_with"]).
Definition YaCt(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example division_has_no_guest_stores:forallb(YaE YaCt YVQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YaQR(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition YJq(p:prog 64):=YaQR p || arithmetic_read_only YWy p.
Definition receipt_writers:=map strlit["create_ether";"lst_new";"encode_receipt";"lst_push";"clear_account_preserving_balance"].
Definition YbNp f:=existsb(fun k=>bool_decide(f=k))receipt_writers.
Definition receipt_callee f:=YWy f ||(YQW f ||YbNp f).
Example receipt_writes_checked:YeM YJq receipt_callee YbZ=true.
Proof. vm_compute;reflexivity. Qed.


Theorem YkyS {F}(s t:state 64 F)frame:code s=Yi ->
(forall p,List.In p(invariant_sites YJq YbZ) ->YaQR p=true ->
YdX YbZ s(fun st=>holds frame(memory st))p) ->
(forall p f args,List.In p(invariant_sites YJq YbZ) ->YbNp f=true ->YJ p f args ->
YcC YbZ s(fun st=>holds frame(memory st))p f args) ->evaluate(YbZ,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Stores Calls Run Initial;set(P:=fun st:state 64 F=>holds frame(memory st)).
assert(Safe:YdX YbZ s P YbZ).
{ refine(Ych0 YbZ s P _ YJq receipt_callee YbZ receipt_writes_checked _ _).
- intros x y Eq;unfold P;rewrite(f_equal fst Eq:memory y=memory x);auto.
- intros p In Leaf u r v At Live E Flow.
unfold YJq in Leaf;destruct(YaQR p)eqn:Store in Leaf.
+ exact(Stores p In Store u r v At Live E Flow).
+ change(arithmetic_read_only YWy p=true)in Leaf.
pose proof(Ydf _ Y8M p Leaf u v r(YN _ _ C _ _ At)E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
- intros p f args In Allow Here;unfold receipt_callee in Allow;destruct(YWy f)eqn:R in Allow.
+ intros u b ls rt r v At Live(vs & A & L & Tick)E Good.
pose proof(YN _ _ C _ _ At)as Cu;rewrite Cu in L.
pose proof(Y8M f R vs b ls rt L(set_locals ls(dec_clock u))v r Cu E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
+ destruct(YQW f)eqn:Div in Allow;[|exact(Calls p f args In Allow Here)].
unfold YQW in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(Yeh YaCt YVQ division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *;apply(holds_local frame(memory entry)(memory v));[|exact Live].
intros addr Owned;refine(YgH b entry addr Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(YaT _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end. }
exact(Safe s None t(reached_root _ _)Initial Run Logic.I).
Qed.
End QjH.

Module Qti.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qg7 Qao6.
Definition YeFT:=DecCall(strlit "p")One(strlit "alloc")[YdwU]YcRr.
Lemma YhZ3 {F}:@YaYR(strlit "l")24 F YeFT.
Proof.
unfold YeFT,YcRr,Yh;cbn[guestFn_lst_new body].
apply YgOX;[discriminate|].
repeat first[apply YgOY|
lazymatch goal with |- YaYR _ _(Seq(Store(Op asm.Add[_;Const(n2w ?off)]) ?e) ?q) =>
apply(YgOZ(strlit "l")24 e off q);[vm_compute;reflexivity|]end].
Qed.
Theorem YavT {F} (s t : state 64 F)hp r a :
mapped s -> Yo s hp -> w2n hp <= w2n Yy ->
w2n a + 8 <= w2n hp ->
evaluate(Yh guestFn_lst_new,s) = (r,t) ->
memory t a = memory s a.
Proof.
intros Map Heap Limit Below Run.
change(evaluate(DecCall(strlit "l")One(strlit "alloc")
[Const(n2w 24)]YeFT,s) = (r,t))in Run.
destruct(Yex0 _ _ _ _ s t r(proj1 Map)Run)
as[Keep|(size & ls & val & mid & last & Args & Param & Alloc & Tail & Memory & Keep)].
- exact(Keep a).
- change(Some[ValWord(n2w 24 : word 64)] = Some[ValWord size])in Args.
injection Args as <-.
destruct(YdK(set_locals ls(dec_clock s))mid(n2w 24)val
(proj1 Map)Param Alloc)as(base & Base & Size & _ & -> & _ & _).
change(Yo s base)in Base. unfold Yo in Heap,Base.
rewrite Heap in Base. injection Base as <-.
specialize(Size Limit).
change(w2n(n2w 24 : word 64))with 24 in Size.
assert(Fit : w2n hp + 24 <= dimword 64)by
(pose proof(w2n_lt(Yaa hp(n2w 24)));lia).
rewrite Memory.
set(entry := set_var(strlit "l") (ValWord hp) (set_locals(locals s)mid))in *.
rewrite(YhZ3 entry last hp r
(YP _(set_locals ls(dec_clock s))_ _ Alloc Map)
(YaS _ _ _)Fit Tail a Below).
exact(Keep a).
Qed.
End Qti.

Module QarF.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Example receipt_heap_track:YBT YbZ=true.
Proof. vm_compute;reflexivity. Qed.
End QarF.

Module QwR.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaC QbL Qae QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qao6 Qti QOX QNq Qmo Qa7 QaJ QY Qad.
Theorem YaV0 {F}(s t:state 64 F)hp rv:
code s=Yi -> Yo s hp -> w2n hp<=w2n Yy ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
let data:=Yaa hp(n2w 24)in
exists esz cap,Ya s(strlit "esz")esz /\ Ya s(strlit "cap")cap /\
Yo t(Yaa data(esz*cap)%w) /\ w2n data+w2n(esz*cap)%w<=w2n(Yaa data(esz*cap)%w)<=w2n Yy /\ rv=ValWord hp /\ w2n hp+24<=w2n data<=w2n Yy /\
Yj t hp 0=panSem.Word data /\Yj t hp 8=panSem.Word(n2w 0) /\Yj t hp 16=panSem.Word cap.
Proof.
intros C Heap Limit Run;cbn zeta.
rewrite fresh_list_syntax in Run.
destruct(Ybbj _ _ _ _ _ _ _ C Run)
as(header & bytes & mid & last & Base & Room & High & Mem & Code & G & Arg & Tail & ->).
unfold Yo in Heap;rewrite Heap in Base;injection Base as <-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as <-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(Ybbj _ _ _ _ one last rv Code Tail)
as(data & size & filled & done_ & Pointer & Space & Top & _ & _ & G2 & Sizes & Stores & ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as <-.
set(data:=Yaa hp(n2w 24))in *.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in *.
assert(Capacity:exists esz cap,Ya s(strlit "esz")esz /\Ya s(strlit "cap")cap /\size=(esz*cap)%w).
{ cbn[YdwU extra.OPT_MMAP eval]in Sizes.
unfold one in Sizes;cbn[set_var set_locals locals]in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;
destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;
try discriminate Sizes;exists w,v;split;[exact E|split;[exact K|injection Sizes as <-;reflexivity]]. }
destruct Capacity as(esz & cap & Esz & Cap & ->).
assert(V:Ya two(strlit "l")hp /\Ya two(strlit "p")data /\Ya two(strlit "cap")cap).
{ unfold two,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L & P & K).
change(evaluate(YcrL,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(Yah4 two two done_ _ _ _ _ rv eq_refl(YdEV two hp data cap L P K)Stores)
as(-> & Globals & W).
exists esz,cap;split;[exact Esz|split;[exact Cap|split]].
- change(FLOOKUP(globals done_)(strlit "heap_ptr")=Some(ValWord(Yaa data(esz*cap)%w))).
rewrite Globals;change(FLOOKUP(globals filled)(strlit "heap_ptr")=Some(ValWord(Yaa data(esz*cap)%w))).
rewrite G2,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Space High)Top)|split;[reflexivity|split;[auto|]]].
change(Yj done_ hp 0=panSem.Word data /\Yj done_ hp 8=panSem.Word(n2w 0) /\Yj done_ hp 16=panSem.Word cap).
unfold Yj;repeat split;rewrite W,YSp;[reflexivity|vm_compute;reflexivity|repeat constructor|
reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Theorem Yex7 {F}(s t:state 64 F)hp rv:
code s=Yi -> Yo s hp -> w2n hp<=w2n Yy ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
let data:=Yaa hp(n2w 24)in
exists cap,Ya s(strlit "cap")cap /\ rv=ValWord hp /\ w2n hp+24<=w2n data<=w2n Yy /\
Yj t hp 0=panSem.Word data /\Yj t hp 8=panSem.Word(n2w 0) /\Yj t hp 16=panSem.Word cap.
Proof.
intros C Hp Limit Run.
destruct(YaV0 s t hp rv C Hp Limit Run)as(esz & cap & _ & Cap & _ & _ & R & Size & Fields).
exists cap;exact(conj Cap(conj R(conj Size Fields))).
Qed.
End QwR.

Module QOi.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Definition Yaev : prog 64 :=
Store(increment(strlit "stable_logs") (n2w 8)) (Var Local(strlit "nl")).
Definition Ya9W(p:prog 64) :=
match p with Store(Op Add[Var Local k;Const off]) (Var Local n) =>
bool_decide(k=strlit "stable_logs") && bool_decide(n=strlit "nl") && bool_decide(off=n2w 8)
| _ => false end.
Definition YaRV(p:prog 64) :=
match p with Seq a b => Ya9W a && negb(Ya9W b) | _ => false end.
Definition YcbA(p:prog 64) :=
match p with DecCall k _ f _ q => bool_decide(k=strlit "stable_logs") &&
bool_decide(f=strlit "lst_new") && YaRV q | _ => false end.
Definition Yb8d mark parent :=
YAm mark parent Yl2 /\
excludes_site(YhI mark parent) (fun _=>true)YbZ=true /\
mark YbZ=false.
Example stable_store_origins :
Yb8d Ya9W YaRV /\ Yb8d YaRV YcbA.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YbNr {F} mark parent(s u:state 64 F)q :
Yb8d mark parent -> code s=Yi ->
reached YbZ s q u -> mark q=true ->
exists p v,reached YbZ s p v /\ child_run p v q u /\ parent p=true.
Proof.
intros((D & P) & Root & Off)C At Mark.
destruct(Ygb mark parent Yl2 D P YbZ s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.

Import QwR.
Lemma Yg9S {F} (s u:state 64 F) (out:word 64) :
mapped s -> YjF(Ykk(w2n out+96))s ->
reached YbZ s Yaev u ->
exists hp data,Ya u(strlit "stable_logs")hp /\ w2n out+96<=w2n hp /\ w2n hp+24<=w2n data<=w2n Yy /\ Yj u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct stable_store_origins as(First & Second).
destruct(YbNr _ _ _ _ _ First(proj1 M)At eq_refl)as(q & v & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn[YaRV]in Q;apply andb_true_iff in Q as(L & R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(YbNr _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YaRV];rewrite R;reflexivity))
as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn[YcbA]in B.
apply andb_true_iff in B as(Names & _);apply andb_true_iff in Names as(K & N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
pose proof H as(vs & _ & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;
assert(Inside:reached YbZ s(Yh guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(Yo8 _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Inside eq_refl)
as(hp & Heap & Old & Limit).
destruct(Yex7(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))
as(cap & _ & -> & Room & Ptr & _).
exists hp,(Yaa hp(n2w 24));split;[apply YaS|auto].
Qed.

Lemma Yg9T {F} (s u:state 64 F) (out:word 64) :
mapped s -> YjF(Ykk(w2n out+96))s ->
reached YbZ s Yaev u ->
exists hp,Ya u(strlit "stable_logs")hp /\ w2n out+96<=w2n hp /\ w2n hp<=w2n Yy.
Proof.
intros M Floor At;destruct(Yg9S s u out M Floor At)as(hp & data & Ptr & Old & Room & _).
exists hp;split;[exact Ptr|lia].
Qed.
End QOi.

Module QSo.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Definition YbQG(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition YdYL(p:prog 64):=match p with
|Seq a b=>Ya9W a && YbQG b|_=>false end.
Example stable_data_origins:Yb8d YbQG YdYL.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Ye9Z p:Ya9W p=true -> p=Yaev.
Proof.
destruct p;try discriminate;unfold Ya9W;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as((K & N) & O).
apply bool_decide_spec in K,N,O;subst;reflexivity.
Qed.

Definition YaLa:=panLang.Load One(increment(strlit "stable_logs")(n2w 0)).
Theorem Yg9V {F}(s u:state 64 F)(out:word 64)q v:
mapped s -> YjF(Ykk(w2n out+96))s ->
reached YbZ s(Dec(strlit "stable_lp")One YaLa q)u ->
eval u YaLa=Some v ->
exists data,v=ValWord data /\w2n out+96<=w2n data<=w2n Yy.
Proof.
intros M Floor At V.
destruct(YbNr _ _ _ _ _ stable_data_origins(proj1 M)At eq_refl)as(p & x & Seen & Edge & Q).
destruct p;try discriminate Q;cbn[YdYL]in Q;apply andb_true_iff in Q as(A & B).
apply Ye9Z in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached YbZ s Yaev x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(Yg9S s x out M Floor Site)as(hp & data & H & Old & Room & Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybi _ _ _ _ Write));exact H. }
pose proof(Ybc _ _ _(n2w 8)H)as Addr.
assert(Cell:Yj u hp 0=panSem.Word data).
{ unfold Yj in *;rewrite(Ysh x u _(Var Local(strlit "nl"))_(w2n hp+8)
(path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yq by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yq by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(YsV u _ _ _ _ _ Pos Cell V)|lia].
Qed.
End QSo.

Module QPw.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QSo Qak QcJ QaY QbN Qh2 QiC Qiz.
Definition YaIh name:exp 64:=Op asm.Add[Var Local name;Panop Mul[Var Local(strlit "i");Const(n2w 8)]].
Definition Yaeu := Store(YaIh(strlit "stable_lp"))(panLang.Load One(YaIh(strlit "lp"))).
Definition YeGO :prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition YaRT := Seq Yaeu YeGO.
Definition YahV := While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nl")))YaRT.
Definition YaEq {F}(s:state 64 F)data :=exists i,Ya s(strlit "stable_lp")data /\
Ya s(strlit "i")(n2w i) /\ w2n data+i*8<dimword 64.

Lemma YbgW {F} (s:state 64 F)name data i:
Ya s name data ->Ya s(strlit "i")(n2w i) ->
eval s(YaIh name)=Some(ValWord(data+n2w(i*8))%w).
Proof.
intros D I;unfold YaIh;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 8)+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.

Lemma Yliu {F}(s t:state 64 F)data:
YaEq s data ->evaluate(Yaeu,s)=(None,t) ->YaEq t data.
Proof.
intros(i & D & I & Fit)W;exists i;unfold Ya;rewrite(proj1(Ybi _ _ _ _ W));auto.
Qed.

Lemma Yg9X {F}(s t:state 64 F)data:
mapped s ->YaEq s data ->evaluate(YaRT,s)=(None,t) ->YaEq t data.
Proof.
intros M(i & D & I & Fit)Run.
destruct(Ya3 _ _ _ _ Run)as(u & Put & Step).
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Yhm _ _ _ V)as[w ->].
destruct(YbE _ _ _ _ _ _(YbgW s _ data i D I)V Put)as(Domain & _).
rewrite(proj2 M)in Domain;apply YBS in Domain as(_ & Limit);rewrite Yq in Limit by lia.
destruct(YcU _ _ _ _ Step)as(v & A & ->).
pose proof(proj1(Ybi _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybc _ _ _ _ Iu)in A;injection A as <-.
exists(i+1);split;[apply Yav;[discriminate|unfold Ya;rewrite Loc;exact D]|].
rewrite <-word_add_n2w;split;[apply YaS|].
change(heapEnd)with 33806089704 in Limit;change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition Ylit(p:prog 64):=p=YahV \/p=YaRT \/p=Yaeu \/p=YeGO.
Theorem YeVS {F}(s u:state 64 F)data p:
mapped s ->YaEq s data ->reached YahV s p u ->YaEq u data.
Proof.
intros M Init At.
assert(All:Ylit p /\ YaEq u data).
{ induction At as[|q v p u Prev IH Edge];[split;[left;reflexivity|exact Init]|].
destruct IH as([->|[->|[->| ->]]] & Cursor).
- unfold YahV in Edge;inversion Edge;subst.
+ split;[right;left;reflexivity|exact Cursor].
+ split;[left;reflexivity|].
match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
* eapply(Yg9X(dec_clock v));[exact(path_mapped _ _ _ _ M Prev)|exact Cursor|eassumption].
* exfalso;match goal with H:evaluate(YaRT,_)=(Some panSem.Continue,_) |- _ =>
exact(Ywh YaRT eq_refl _ _ _ H)end.
- unfold YaRT in Edge;inversion Edge;subst.
+ split;[right;right;left;reflexivity|exact Cursor].
+ split;[right;right;right;reflexivity|eapply Yliu;eassumption].
- inversion Edge.
- inversion Edge. }
exact(proj2 All).
Qed.
End QPw.

Module QJa.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Definition YdP4 := [(0,strlit "tx_regular_gas");(8,strlit "tx_state_gas_nat");
(48,strlit "tx_blob_gas_used");(16,strlit "tx_gas_used")].
Definition YaQO(p:prog 64):=match p with
|Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "bo") | _=>false end.
Example receipt_counter_sites_checked :
filter YaQO(invariant_sites YJq YbZ) =
map(fun entry=>accumulate(fst entry)(snd entry))YdP4.
Proof. vm_compute;reflexivity. Qed.

Theorem YkOh {F}(start en ret:state 64 F)lower out :
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ybe en ->lower<=clock ret ->
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists bo,FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64.
Proof.
intros M B Prior Saved Visit Time Run.
pose proof(YcX8 _ _ _ Run)as Earlier.
destruct(YedI start en(lower+1)M B Prior Saved Visit ltac:(lia))as(bo & hp & Name & Heap & Old & Lim).
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
destruct(YCf en ret _ C Run)as(buf & Ret & Ptr & Bound).
unfold ValWord in Ret;injection Ret as <-;rewrite Heap in Ptr;injection Ptr as <-.
exists bo;split.
- rewrite(Yao _ _(proj1 block_output_name_checked) (Ybe,en)C eq_refl _ _ Run);exact Name.
- split;[exact Old|specialize(Bound Lim);change(w2n hp+96<=2952790016)in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.




Import QPw.
Definition Ygsp {F}(s:state 64 F)frame :=
(forall p,List.In p(invariant_sites YJq YbZ) -> YaQR p=true ->
p<>Yaev -> p<>Yaeu -> YaQO p=false ->
YdX YbZ s(fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites YJq YbZ) -> YbNp f=true -> f<>strlit "lst_new" ->
YJ p f args -> YcC YbZ s(fun st=>holds frame(memory st))p f args).
End QJa.

Module QCV.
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
Import Qac QJ QT QN Qaf Qfo Qei Qc7 QU QQ Qab QZ QaP Qao QFi Qdv Qde Qae Qat QaC QapV QbU Qyg Qbw QanT QaL Qaa Qam Qdr Qbt QgF QJa QG Qai QjZ Qjm.
Open Scope N_scope.
Local Opaque Yi evaluate Ybe.
 
Definition wrapper_call(f:funname)(args:list(exp 64)):bool:=
(bool_decide(f=strlit "memzero") &&match args with[Var Local k;Const n]=>bool_decide(k=strlit "out") &&(w2n n=?96)|_=>false end) ||
existsb(fun g=>bool_decide(f=strlit g))["account_deployable";"process_create_message";"process_message";"frame_state_gas_used"].
Example wrapper_body_checked:out_checked wrapper_call Y0I=true /\
YoO(Yh guestFn_memzero)=true /\
checked_frame_control YbSZ(frame_call(fun _=>false)0)(Yh guestFn_frame_state_gas_used)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdsU(f:funname):=List.In f(map strlit["account_deployable";"process_create_message";"process_message"]).


 


 
End QCV.

Module QDg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qac QJ QT QN Qaf Qfo Qei Qc7 QU QQ Qab QZ QaP Qao.
Open Scope N_scope.
Import QFi.
 
Inductive top_reached {F}(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|top_root:top_reached root start root start
|top_seq_left p q s:top_reached root start(Seq p q)s ->top_reached root start p s
|top_seq_right p q s u:top_reached root start(Seq p q)s ->evaluate(p,s)=(None,u) ->top_reached root start q u
|top_branch g p q s w:top_reached root start(If g p q)s ->eval s g=Some(ValWord w) ->
top_reached root start(if negb(bool_decide(w=n2w 0))then p else q)s
|YblZ x sh e p s val:top_reached root start(Dec x sh e p)s ->eval s e=Some val ->sh=shape_of val ->
top_reached root start p(set_var x val s)
|top_cont key sh f args q s body ls rt val u:top_reached root start(DecCall key sh f args q)s ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh ->shape_of val=rt ->top_reached root start q(set_var key val(set_locals(locals s)u)).
Arguments top_root {F root start}.
Arguments top_seq_left {F root start}.
Arguments top_seq_right {F root start}.
Arguments top_branch {F root start}.
Arguments YblZ {F root start}.
Arguments top_cont {F root start}.
Lemma YbAd {F}{root}{start:state 64 F}{p s}:top_reached root start p s ->reached root start p s.
Proof.
induction 1;[apply reached_root|..];(eapply reached_child;[exact IHtop_reached|]);
first[apply seq_left_run|apply seq_right_run;eassumption|apply branch_run;eassumption|apply dec_run;eassumption|eapply continuation_run;eassumption].
Qed.
Lemma Ylzz {F} root(start:state 64 F)p s q u:top_reached root start p s ->top_reached p s q u ->top_reached root start q u.
Proof.
intros Head Tail;induction Tail;[exact Head|eapply top_seq_left;exact IHTail|eapply top_seq_right;[exact IHTail|eassumption]
|eapply top_branch;[exact IHTail|eassumption]|eapply YblZ;[exact IHTail|eassumption|eassumption]|eapply top_cont;[exact IHTail|eassumption..]].
Qed.
Section TopFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,top_reached root start p st ->YJ p f args ->allow f args=true ->
Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as <- <- end;split;[cbn[memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
Lemma Ylzd p:out_checked allow p=true ->forall s t r,top_reached root start p s ->evaluate(p,s)=(r,t) ->YWf r ->
YeNJ a o w s ->memory t a=w /\(r=None ->Ya t YaXw o).
Proof.
induction p;cbn[out_checked];intros Q st t r R E Good(Out & Live);try discriminate Q;pose proof E as E0;
pose proof(YN _ _(proj1 M)_ _(YbAd R))as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- triv.
- apply andb_true_iff in Q as[K B];apply YdHf in K.
destruct(eval st e)as[val|]eqn:V;[|triv];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|triv].
destruct(evaluate(p,_))as[o' u]eqn:Body;injection E as <- <-.
assert(In:YeNJ a o w(set_var m val st)).
{ split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Out]|exact Live]. }
destruct(IHp B _ _ _(YblZ _ _ _ _ _ _ R V S)Body Good In)as(L & H).
split;[exact L|intros ->;specialize(H eq_refl);unfold Ya in *;cbn[set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct v;[|discriminate Q];apply YdHf in Q.
destruct(eval st e)as[val|];[|triv];destruct(is_valid_value _ _ _ _);[|triv];injection E as <- <-.
split;[exact Live|intros _;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- repeat match type of Q with context[match ?x with _=>_ end]=>destruct x;try discriminate Q end.
apply andb_true_iff in Q as[K Cb];apply bool_decide_spec in K;match type of K with ?k=_=>subst k end;apply N.leb_le in Cb.
destruct(eval st(Op asm.Add[Var Local YaXw;Const w0]))as[[[dst]| |]|]eqn:A;try solve[triv].
destruct(eval st e0)as[val|];[|triv].
destruct(mem_stores _ _ _ _)as[mem|];injection E as <- <-;[|split;[exact Live|intros _;exact Out]].
pose proof A as A1;cbn[eval extra.OPT_MMAP]in A1;unfold Ya in Out;rewrite Out in A1;cbn in A1.
injection A1 as Dst;rewrite(proj1 WORD_ADD_0)in Dst.
assert(Low:w2n o<=w2n dst).
{ rewrite <-Dst,<-(n2w_w2n w0),Yq by lia;lia. }
split;[|intros _;exact Out].
rewrite(Ysh st _ _ e0 dst(w2n o) (path_mapped _ _ _ _ M(YbAd R))A Low E0 a ltac:(lia));exact Live.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o1 u]eqn:L.
destruct o1 as[x|].
+ injection E as <- <-;exact(IHp1 A _ _ _(top_seq_left _ _ _ R)L Good(conj Out Live)).
+ destruct(IHp1 A _ _ _(top_seq_left _ _ _ R)L Logic.I(conj Out Live))as[L1 H1].
exact(IHp2 B _ _ _(top_seq_right _ _ _ _ R L)E Good(conj(H1 eq_refl)L1)).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[ww]| | ]|]eqn:G;try solve[triv].
pose proof(top_branch _ p1 p2 _ _ R G)as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good(conj Out Live))|exact(IHp2 B _ _ _ BR E Good(conj Out Live))].
- lazymatch type of R with top_reached _ _(Call ?x _ _)_=>destruct x as[[[[kind key]|] [handler|]]|]end;try destruct kind;try discriminate Q.
all:try(apply andb_true_iff in Q as[K Q];apply YdHf in K).
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|triv].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|triv].
all:destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:B.
all:destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof(Calls _ _ _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Q Out Entry B Live)as D.
all:repeat match type of E with context[if ?b then _ else _]=>destruct b end;injection E as <- <-.
all:split;[exact D|intros Hn;try discriminate Hn;unfold Ya in *;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;try destruct(decide _);congruence].
- apply andb_true_iff in Q as[Q B];apply andb_true_iff in Q as[K Af];apply YdHf in K.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|triv].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|triv].
destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof(Calls _ _ _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Af Out Entry Run Live)as D.
destruct(_ && _)%bool eqn:Sh;[|triv];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[res z]eqn:Body;injection E as <- <-.
lazymatch type of Body with evaluate(_,?x)=_=>assert(In:YeNJ a o w x)end.
{ split;[unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact D]. }
destruct(IHp B _ _ _(top_cont _ _ _ _ _ _ _ _ _ _ _ R Entry Run S T)Body Good In)as(L1 & H1).
split;[exact L1|intros ->;specialize(H1 eq_refl);unfold Ya in *;cbn[set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct(eval st e);[destruct(_<=?_)|];triv.
Qed.
Theorem Ylzc p s t v:out_checked allow p=true ->top_reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->
Ya s YaXw o ->memory s a=w ->memory t a=w.
Proof. intros Q R E Out Live;exact(proj1(Ylzd p Q s t _ R E Logic.I(conj Out Live))). Qed.
End TopFrame.
End QDg.

Module QFz.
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
Import Qac QJ QT QN Qaf Qfo Qei Qc7 QU QQ Qab QZ QaP Qao QFi Qdv Qde Qae Qat QaC QapV QbU Qyg Qbw QanT QaL Qaa Qam Qdr Qbt QgF QJa QG Qai QjZ Qjm.
Open Scope N_scope.
Local Opaque Yi evaluate Ybe.
Import QCV QDg.
 
Lemma YlzC {F}(en x:state 64 F)(a o:word 64):
w2n a+8<=w2n o ->w2n o+96<=dimword 64 ->code x=Yi ->top_reached Ybe en Y0I x ->
(forall p st f args pc ls sh v u,YdsU f ->top_reached Ybe en p st ->YJ p f args ->
QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
forall p st f args pc ls sh v u,top_reached Y0I x p st ->YJ p f args ->wrapper_call f args=true ->
Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=memory x a ->memory u a=memory x a.
Proof.
intros Below Fit Cx Body Driver p st f args pc ls sh v u R Here Allow Out Entry Run Live.
pose proof(YN _ _ Cx _ _(YbAd R))as Cs.
unfold wrapper_call in Allow;apply orb_true_iff in Allow as[Zero|Helper].
- apply andb_true_iff in Zero as[Z Shape];apply bool_decide_spec in Z;subst f.
repeat match type of Shape with context[match ?x with _=>_ end]=>destruct x;try discriminate Shape end.
apply andb_true_iff in Shape as[K N];apply bool_decide_spec in K;apply N.eqb_eq in N;match type of K with ?k=_=>subst k end.
destruct Entry as(vs & A & L & Tick).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A;cbn in A;injection A as <-.
unfold lookup_code in L;rewrite Cs,YX1 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of N with w2n ?c=_=>rewrite <-(n2w_w2n c),N in Run end.
lazymatch type of Run with evaluate(_,?st0)=_=>set(entry:=st0)in Run end.
assert(D:Ya entry(strlit "dst")o)by reflexivity.
assert(Nw:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(Ya6l entry o 96 a D Nw ltac:(change(128<18446744073709551616);lia)ltac:(lia) (or_introl Below))as[W B].
assert(Ce:code entry=Yi)by exact Cs.
assert(Layout:Yeil(Yh guestFn_memzero)entry a 0).
{ split;[intros e value s0 dst val Rch _;exact(W e value s0 dst val Rch)|intros e value s0 dst Rch _;exact(B e value s0 dst Rch)]. }
rewrite(YcLy _ _ _ _ Ce Layout(Yh guestFn_memzero,entry)(reached_root _ _) (proj1(proj2 wrapper_body_checked))_ _ Run(N.le_0_l _)).
exact Live.
- apply existsb_exists in Helper as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
1-3:lazymatch type of Here with YJ _ ?f _=>
rewrite(Driver p st f args pc ls sh v u ltac:(cbn[YdsU map List.In];tauto) (Ylzz _ _ _ _ _ _ Body R)Here Entry Run);exact Live end.
pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
exact(Ybo5(Yh guestFn_frame_state_gas_used)(set_locals ls(dec_clock st))
(Yij a(memory x a))(fun _=>false)0 _ Cs ltac:(intros f0 vs0 p0 ls0 rt0 Bad;discriminate Bad)
(proj2(proj2 wrapper_body_checked))_ _ v(reached_root _ _)Run Live).
Qed.
 
Theorem YlzD {F}(en ret:state 64 F)(out a:word 64):
mapped en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->
w2n a+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st f args pc ls sh v u,YdsU f ->top_reached Ybe en p st ->YJ p f args ->
QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
memory ret a=memory en a.
Proof.
intros M Run Below Fit Driver.
pose proof(YcX8 _ _ _ Run)as Spent.
destruct(YCf en ret _(proj1 M)Run)as(o & V & Hp & _);unfold ValWord in V;injection V as <-.
pose proof Run as Run0.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & Ret).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof Look as Look0.
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdK entry mid(n2w 96)value(proj1 M)eq_refl Call)as(p & Heap & _ & _ & -> & Mem & _).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;rewrite Hp in Heap;injection Heap as <-.
set(x:=set_var(strlit "out")(ValWord out)(set_locals(locals en)mid))in Tail.
assert(Body:top_reached Ybe en Y0I x).
{ assert(Root:top_reached Ybe en(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y0I)en).
{ pose proof(@top_root F Ybe en)as R0;rewrite(proj1 wrapper_allocation)in R0 at 2.
refine(top_seq_right _ _ _ _ R0 _);rewrite evaluate_eqn;reflexivity. }
eapply top_cont;[exact Root|exists[ValWord(n2w 96)];split;[reflexivity|split;[exact Look0|lia]]|exact Call|reflexivity|reflexivity]. }
assert(Outx:Ya x(strlit "out")out)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(YbAd Body)).
pose proof(YlzC en x a out Below Fit(proj1 Mx)Body Driver)as Calls.
pose proof(Ylzc Y0I x a out(memory x a)Mx Below Fit wrapper_call Calls Y0I x u _
(proj1 wrapper_body_checked)top_root Tail Outx eq_refl)as Kept.
subst ret;unfold YcP;cbn[memory set_locals];rewrite Kept;unfold x;cbn[memory set_var set_locals];rewrite Mem;reflexivity.
Qed.
End QFz.

Module QFE.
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
Import Qac QJ QT QN Qaf Qfo Qei Qc7 QU QQ Qab QZ QaP Qao QFi Qdv Qde Qae Qat QaC QapV QbU Qyg Qbw QanT QaL Qaa Qam Qdr Qbt QgF QJa QG Qai QjZ Qjm.
Open Scope N_scope.
Local Opaque Yi evaluate Ybe.
Import QDg QCV QFi Qik Qne Qad.
Import alignment.
Local Opaque Y0I.
 


Definition zero_call:=match Y0I with Seq z _=>z|_=>Skip end.
Definition Ydwt:=match Y0I with Seq _ d=>d|_=>Skip end.
Definition YcJM:=match Ydwt with Dec _ _ _ b=>b|_=>Skip end.
Definition YcgW:=match YcJM with Seq i _=>i|_=>Skip end.
Definition Yeez:=match YcJM with Seq _ r=>r|_=>Skip end.
Definition branch_guard:=match YcgW with If g _ _=>g|_=>Const(n2w 0)end.
Definition YcNZ:=match YcgW with If _ d _=>d|_=>Skip end.
Definition Yeet:=match YcgW with If _ _ e=>e|_=>Skip end.
Definition YfNV:=match YcNZ with DecCall _ _ _ a _=>a|_=>[]end.
Definition YenL:=match YcNZ with DecCall _ _ _ _ t=>t|_=>Skip end.
Definition YfkW:=match zero_call with Call k _ _=>k|_=>None end.
Fixpoint dep_ahead(p:prog 64):bool:=match p with
|DecCall _ _ f _ b=>bool_decide(f=strlit "account_deployable")||dep_ahead b
|Call _ f _=>bool_decide(f=strlit "account_deployable")
|Seq a b|If _ a b=>dep_ahead a||dep_ahead b
|Dec _ _ _ b=>dep_ahead b
|_=>false end.
Local Transparent Y0I.
Example wrapper_spine:
Y0I=Seq zero_call Ydwt /\Ydwt=Dec(strlit "frame")One(Const(n2w 0))YcJM /\
YcJM=Seq YcgW Yeez /\YcgW=If branch_guard YcNZ Yeet /\
YcNZ=DecCall(strlit "dep")One(strlit "account_deployable")YfNV YenL /\
zero_call=Call YfkW(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)] /\YfkW=Some(None,None) /\
dep_ahead zero_call=false /\dep_ahead Yeez=false /\dep_ahead Yeet=false /\dep_ahead YenL=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Y0I zero_call Ydwt YcJM YcgW Yeez branch_guard YcNZ Yeet YfNV YenL YfkW.


Definition YgFo {F}(en s:state 64 F)(out:word 64):=
Ya s(strlit "out")out /\(exists hs,Yo s hs /\aligned 3 hs /\w2n out<=w2n hs<=w2n Yy) /\
FLOOKUP(globals s)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals s)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs s=memaddrs en /\be s=be en /\(forall a,w2n a+8<=w2n out ->memory s a=memory en a).
Lemma Ybnt {F}(en u:state 64 F)out body ls rt val:code en=Yi ->Yo en out ->w2n out<=w2n Yy ->
QJ.entry_call en(strlit "alloc")[Const(n2w 96)]body ls rt ->
evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return val),u) ->
YgFo en(set_var(strlit "out")val(set_locals(locals en)u))out.
Proof.
intros C Hp Lim(vs & A & L & Tick)Run.
change(Some[ValWord(n2w 96:word 64)]=Some vs)in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Be.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdK st u(n2w 96)val C eq_refl Run)as(p & Heap & Room & Hi & -> & Mem & G)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;unfold Yo in Hp;rewrite Hp in Heap;injection Heap as <-.
unfold YgFo,Ya,Yo;cbn[set_var set_locals locals globals memory memaddrs be].
rewrite G;cbn[set_locals dec_clock set_clock globals]in *.
split;[rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]|].
split;[exists(Yaa out(n2w 96));rewrite FLOOKUP_UPDATE;destruct(decide _);[|congruence];split;[reflexivity|split;[apply aligned_align|]]|].
{ pose proof(Room ltac:(lia))as R;rewrite w2n_n2w,N.mod_small in R by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !FLOOKUP_UPDATE;destruct(decide _);[discriminate|];destruct(decide _);[discriminate|].
split;[reflexivity|split;[reflexivity|split;[exact Dom|split;[exact Be|intros a _;rewrite Mem;reflexivity]]]].
Qed.
Ltac spine_rw H:=destruct wrapper_spine as(S1 & S2 & S3 & S4 & S5 & S6 & _);
first[rewrite S1 in H|rewrite S2 in H|rewrite S3 in H|rewrite S4 in H|rewrite S5 in H|idtac].
End QFE.

Module QEs.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP.
Import Parameters.
Import alignment.
Local Opaque Ys7 Ywd YGo YbGK strip_decs ld Y07 YUy.
Lemma YfMj {F} name sh e p(s t:state 64 F)x:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag x),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag x),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Example finish_tail_quiet:evm_free Yeu(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_order_up cap cap' g:cap<=cap' ->YdS cap g ->YdS cap' g.
Proof. intros L(fp & sp & F1 & S1 & O);exists fp,sp;repeat split;try assumption;lia. Qed.
 
Import Qmh QlF QjC Qj5.


Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(YfMj _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:Yaoz Rr fs_ok)root(start s t:state 64 F)base oev ocont rec ev x:
code start=Yi ->YoO root=true ->decls_good Yn9 root=true ->Yuq Yn9 start ->
YJK start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->
Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->YVU p=true ->excludes_site YB3 neutral p=true ->check_live false p=true ->YpF p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YdS(w2n rec)(globals w) ->Y4h p w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->
exists rec' ev',Yvz t base oev ocont rec' ev' /\YdS(w2n rec')(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->Yuq Yn9 w)
by(intros p w P;exact(proj1(YasM Yn9 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YJK w).
{ intros p w P;destruct Es as(y & Gy & Sy);pose proof(Ya7L root start p w _ _ P Gy)as Hg;destruct Hg as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YaJR st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YaJR st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,Yvz u11 base oev ocont pr pa /\YdS(w2n pr)(globals u11)).
{ destruct Final as(pr & pa & Pl & Rest);exists pr,pa;rewrite Gend.
split;[exact(YIF _ _ _ _ _ _ _ Mend Gend Pl)|].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq Ys7(Seq Y07(Seq YUy(Seq Ywd
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq Ys7(Seq Y07(Seq YUy(Seq Ywd
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yvz w base oev ocont rec0 ev0)by exact(YIF s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:YdS(w2n rec0)(globals w))by exact Order.
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->YJj rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YJj,YaLb;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start Ys7 w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr Ys7 w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',Yvz u11 base oev ocont rec' ev' /\YdS(w2n rec')(globals u11)).
{ pose proof(YIP _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' & Er & A1)|(y1 & A1 & E12)].
- injection Er as <-.
pose proof(YagG Ys7 w w u11 Ys7 _ base oev ocont rec0 ev0 Cw(Y0a root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF Ys7 w rec0 RrPre Fp SXp SLp YbGI(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & _).
exists rec0,ev0;split;[exact P1|exact(YXc Ys7 w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)].
- pose proof(YagG Ys7 w w y1 Ys7 None base oev ocont rec0 ev0 Cw(Y0a root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF Ys7 w rec0 RrPre Fp SXp SLp YbGI(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & Keep1).
pose proof(YXc Ys7 w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key Ys7=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(YeV key(Ys7,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(YIP _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' & Er & A2)|(y2 & A2 & E13)].
{ exfalso;injection Er as <-.
assert(Cy1:code y1=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yjh(Y07,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(YIP _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' & Er & A3)|(y3 & A3 & E14)].
{ exfalso;injection Er as <-.
assert(Cy2:code y2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yjh(YUy,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(YdFM y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' & m48' & m56' & P3 & Gap' & _ & _ & _ & _ & _ & _).
pose proof(YajQ _ _ _ _ A2)as Hy2;destruct Hy2 as(e2 & _ & Y2).
pose proof(YajQ _ _ _ _ A3)as Hy3;destruct Hy3 as(e3 & _ & Y3).
assert(O3:YdS(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(YsU ev0 Rd);lia|].
destruct O1 as(fp & sp & Fo1 & So1 & Oo);exists fp,sp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq Ywd(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start Ywd y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr Ywd y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=Yi)by exact(YN _ _ C0 _ _ Ry3).
pose proof(YIP _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' & Er & A4)|(y4 & A4 & E15)].
+ injection Er as <-.
pose proof(YagG Ywd y3 y3 u11 Ywd _ base oev ocont prev' parent Cy3(Y0a root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF Ywd y3 prev' RrPost Fq SXq SLq Ydvc(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4 & _).
exists prev',parent;split;[exact P4|exact(YXc Ywd y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)].
+ exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(Yjh(_,y4)(YN _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' & ev' & Pf & Of).
exists rec',ev';split;[refine(YIF u11 _ _ _ _ _ _ _ _ Pf);reflexivity|exact Of].
Qed.
End QEs.

Module QGY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import list.
Import finite_map alist.
Import Qgg QbD QU QJ.
Open Scope N_scope.
 
Definition YdYZ:=List.map strlit["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Lemma Yljk:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun k=>(k,One))YdYZ,(Yh guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ya8d {A B}(R:A->B->Prop)x xs vs:LIST_REL R(x::xs)vs ->exists y ys,vs=y::ys /\R x y /\LIST_REL R xs ys.
Proof. inversion 1;subst;eauto. Qed.
Lemma YeZn {A B}(R:A->B->Prop)vs:LIST_REL R[]vs ->vs=[].
Proof. inversion 1;reflexivity. Qed.
Theorem Ylji {F}(s:state 64 F)(vs:list(v 64))pc ls rt:code s=Yi ->
lookup_code(code s)(strlit "start_child")vs=Some(pc,(ls,rt)) ->
pc=Yh guestFn_start_child /\exists a b c d e f g h,vs=[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
ls=FEMPTY |++ ZIP(YdYZ,vs).
Proof.
intros C L;unfold lookup_code in L;rewrite C,Yljk in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _;split;[reflexivity|].
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn[List.map YdYZ]in B.
do 8(let y:=fresh "y" in let S:=fresh "S" in let W:=fresh "W" in
let B2:=fresh "Bn" in destruct(Ya8d _ _ _ _ B)as(y & ? & -> & S & B2);clear B;rename B2 into B;cbn[snd]in S;destruct(Ye4 y(eq_sym S))as(W & ->)).
rewrite(YeZn _ _ B).
do 8 eexists;split;reflexivity.
Qed.
Theorem Yday {F}(s:state 64 F)args pc ls rt:code s=Yi ->entry_call s(strlit "start_child")args pc ls rt ->
let e:=set_locals ls(dec_clock s)in
pc=Yh guestFn_start_child /\exists a b c d x f g h,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord b;ValWord c;ValWord d;ValWord x;ValWord f;ValWord g;ValWord h] /\
Ya e(strlit "cm")a /\Ya e(strlit "kind")b /\Ya e(strlit "child_mark")c /\Ya e(strlit "child_mem_mark")d /\
YiE e Yfw.
Proof.
intros C(vs & A & L & _)e.
destruct(Ylji s vs pc ls rt C L)as(Pc & a & b & c & d & x & f & g & h & -> & ->).
split;[exact Pc|exists a,b,c,d,x,f,g,h;split;[exact A|]].
unfold e,Ya,YiE;cbn[set_locals locals YdYZ List.map ZIP].
split;[|split;[|split;[|split]]];
[rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity..|].
intros k In;cbn[Yfw List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity.
Qed.
End QGY.

Module QF2.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao.
Import Parameters.
Import alignment.
Import LowCells QbU QapV Qagq Qax.
Import list.
Import alist.
Import QpI Qax.
Open Scope N_scope.
 
Definition cm_w(f:funname):bool:=bool_decide(f=strlit "child_message").
Definition Yh4Y:list funname:=map strlit
["op_dispatch"; "run_frames"; "process_message"; "process_create_message"; "child_message"; "generic_create";
"op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall";
"process_message_call"; "process_unchecked_system_transaction"; "process_checked_system_transaction";
"process_transaction"; "process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1";
"attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7";
"verify_stateless_new_payload"; "main"].

Definition Ybpi(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))Yh4Y).
Example cm_table:forallb(YaE(w_call cm_w)Ybpi)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Section Callee.
Context {F:Type}.
 


End Callee.


Ltac cmstep:=let g:=fresh in let a:=fresh in let H:=fresh in let E:=fresh in intros g a H;cbn[YJ]in H;
first[(destruct H as[E _];subst;vm_compute;reflexivity)|destruct H].
End QF2.

Module QaZO.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao.
Import Parameters.
Import alignment.
Import LowCells QbU QapV Qagq.
Import list.
Import alist.
Import QpI QGY.
Open Scope N_scope.
 
Definition YdGh(f:funname):bool:=bool_decide(f=strlit "memzero").




Lemma Ygoq:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YjEO {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma YeI3 {F}(s:state 64 F)f args q ls rt a:code s=Yi ->YdGh f=true ->entry_call s f args q ls rt ->
YjEO s args a ->YeI q(set_locals ls(dec_clock s))a.
Proof.
intros C Wf(vs & A & L & _)Ok;unfold YdGh in Wf;apply bool_decide_spec in Wf;subst f.
unfold lookup_code in L;rewrite C,Ygoq in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn[List.map]in B.
destruct(Ya8d _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(Ya8d _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1);rewrite(YeZn _ _ B1)in A.
cbn[snd]in S0,S1;destruct(Ye4 y0(eq_sym S0))as(d & ->);destruct(Ye4 y1(eq_sym S1))as(n & ->).
destruct(Ok d n A)as(Fit & Room & Sep).
apply(Ya6l _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
End QaZO.

Module QGQ.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao.
Import Parameters.
Import alignment.
Import LowCells QbU QapV Qagq.
Import list.
Import alist.
Import QpI QGY QaZO Qax Qbi QhP.
Open Scope N_scope.
 
Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|_=>false end.
Definition YcHl f:=bool_decide(f=strlit "scratch_alloc")||bool_decide(f=strlit "trap_with").
Example alloc_no_stores:forallb(YaE is_store YcHl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcYq:prog 64:=DecCall(strlit "m")One(strlit "scratch_alloc")[panLang.Const(n2w 176)]
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "m");panLang.Const(n2w 176)])(panLang.Return(Var Local(strlit "m")))).
Lemma YgqD:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(YcYq,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yg2w:FLOOKUP Yi(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YjKn {F}(e:state 64 F)fp sp a:code e=Yi ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->(w2n a+8<=w2n fp \/w2n sp<=w2n a) ->YeI YcYq e a.
Proof.
intros C Sp Fp Ord Out.
assert(Gen:forall q u,reached YcYq e q u ->is_store q=true ->YeI q u a ->True)by auto.
clear Gen.
assert(Main:forall q u,reached YcYq e q u ->is_store q=true ->
exists body en,reached body en q u /\YeI body en a).
{ intros q u R Sq.
destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(q1 & u1 & E1 & R1)];[discriminate Sq|].
unfold YcYq in E1;inversion E1;subst.
-  
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
assert(Al:YcHl(strlit "scratch_alloc")=true)by(vm_compute;reflexivity).
pose proof(Yeh is_store YcHl alloc_no_stores _ _ _ _ _ _ C Ent Al)as X.
pose proof(YaT is_store YcHl alloc_no_stores q1(set_locals ls(dec_clock e))q u C X R1)as Off.
rewrite Sq in Off;discriminate Off.
-  
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs & A & L & _);cbn[extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yg2w in L.
destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- _.
assert(Cn:code(set_locals(FEMPTY |++ ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 176)]))(dec_clock e))=Yi)by exact C.
destruct(Yya(n2w 176)_ _ _ Cn ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)
as(p & low & Pp & Lp & Lq & Room & -> & _ & _).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as <-;rewrite Fp in Lp;injection Lp as <-.
specialize(Room Ord).
destruct(Ya5 _ _ _ _ R1)as[(<- & <-)|(q2 & u2 & E2 & R2)];[discriminate Sq|].
inversion E2;subst.
+ destruct(Ya5 _ _ _ _ R2)as[(<- & <-)|(q3 & u3 & E3 & R3)];[discriminate Sq|].
inversion E3;subst.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>rename En into Em end.
assert(Mw:YdGh(strlit "memzero")=true)by(vm_compute;reflexivity).
eexists _,_;split;[exact R3|refine(YeI3 _(strlit "memzero")_ _ _ _ a _ Mw Em _)].
* cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
* intros d n Ae;cbn[extra.OPT_MMAP eval]in Ae;unfold set_var in Ae;cbn[set_locals locals]in Ae;rewrite FLOOKUP_UPDATE in Ae.
destruct(decide _)as[_|Ne];[|contradiction].
injection Ae as <- <-.
change(w2n(n2w 176:word 64))with 176 in *;pose proof(w2n_lt sp).
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|lia]].
+ destruct(Ya5 _ _ _ _ R2)as[(<- & <-)|(q3 & u3 & E3 & R3)];[discriminate Sq|inversion E3]. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Import Qaw QyU QkV.
Import Parameters.
Definition YjKm(f:funname):bool:=bool_decide(f=strlit "msg_new_scratch").
Definition YcYp {F}(s:state 64 F)(a:word 64):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
w2n fp<=w2n sp /\(w2n a+8<=w2n fp \/w2n sp<=w2n a).


 
End QGQ.

Module QHn.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao.
Import Parameters.
Import alignment.
Import LowCells QbU QapV Qagq.
Import list.
Import alist.
Import QpI QaZO QGQ Qbi QnH QaP Qoe Ql5 QkI QZ.
Open Scope N_scope.
 
Definition YbIJ(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition Ycne(sh:shape):option N:=match sh with One=>Some 1
|Comb l=>if forallb YbIJ l then Some(N.of_nat(length l))else None|_=>None end.
Fixpoint tab_find(tab:list(varname*shape))(x:varname):option shape:=match tab with
|[]=>None|(y,sh)::r=>if bool_decide(y=x)then Some sh else tab_find r x end.
Definition Ydd5(tab:list(varname*shape))(N off:N)(v:exp 64):bool:=
(YcAm v &&(off+8<=?N)) ||match v with Var Local x=>match tab_find tab x with
|Some sh=>match Ycne sh with Some n=>(off+8*n<=?N) &&(off+8<=?N)|None=>false end|None=>false end|_=>false end.
Fixpoint slot_only(key:varname)(tab:list(varname*shape))(N:N)(p:prog 64):bool:=match p with
| panLang.Store a v=>match YyK key a with Some off=>Ydd5 tab N off v | None=>false end
| Seq a b|If _ a b=>slot_only key tab N a && slot_only key tab N b
| Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>YbIJ sh' &&YbIJ sh end && slot_only key tab N b
| Assign Local k _=>negb(bool_decide(key=k))
| panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma YleI key tab N p:slot_only key tab N p=true ->framed key p=true /\shape_checked p=true.
Proof.
induction p;cbn[slot_only framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
- apply Bool.andb_true_iff in H as(_ & B);exact(IHp B).
- destruct v;[|discriminate H];split;[exact H|reflexivity].
- apply Bool.andb_true_iff in H as(A & B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
- apply Bool.andb_true_iff in H as(A & B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
Qed.
Lemma one_val(v:panSem.v 64):shape_of v=One ->N.of_nat(length(flatten v))=1.
Proof. destruct v;cbn;intro H;try discriminate H;reflexivity. Qed.
Lemma YfZo(v:panSem.v 64)sh n:shape_of v=sh ->Ycne sh=Some n ->N.of_nat(length(flatten v))=n.
Proof.
intros <-;destruct v as[w|vs|nm fl];cbn[shape_of Ycne];intro H;[injection H as <-;reflexivity| |discriminate H].
destruct(forallb _ _)eqn:All;[injection H as <-|discriminate H].
rewrite map_length in *;clear -All;induction vs as[|x vs IH];[reflexivity|].
cbn[map forallb]in All;apply Bool.andb_true_iff in All as(X & R).
change(flatten(panSem.RStruct(x::vs)))with(flatten x++flatten(panSem.RStruct vs)).
rewrite app_length,Nat2N.inj_add,(one_val x)by(destruct(shape_of x);try discriminate X;reflexivity).
cbn[length];rewrite Nat2N.inj_succ,<-IH by exact R;lia.
Qed.
Lemma Ydfl(a dst:word 64)ws:w2n dst+8*N.of_nat(length ws)<=dimword 64 ->
(w2n a+8<=w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact Logic.I|].
cbn[misses_words length]in *;rewrite Nat2N.inj_succ in Fit,Out;split.
- intro Eq;subst a;lia.
- destruct ws as[|w' ws'];[exact Logic.I|].
cbn[length]in Fit,Out,IH;rewrite Nat2N.inj_succ in Fit,Out.
assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply Yq;change(dimword 64)with 18446744073709551616 in *;lia. }
apply IH;cbn[length];rewrite ?Nat2N.inj_succ;rewrite Step;lia.
Qed.
Definition YaEG {F}(tab:list(varname*shape))(s:state 64 F):=forall x sh v,tab_find tab x=Some sh ->FLOOKUP(locals s)x=Some v ->shape_of v=sh.
Theorem YleR {F} key tab N p:slot_only key tab N p=true ->forall(s:state 64 F)base a,Ya s key base ->YaEG tab s ->
w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->YeI p s a.
Proof.
intros Sl s base a K Ts Fit Out.
assert(Inv:forall q u,reached p s q u ->slot_only key tab N q=true /\Ya u key base /\YaEG tab u).
{ induction 1 as[|p' s' q u R IH Edge];[auto|].
destruct IH as(Sq & Ku & Tu);destruct Edge;cbn[slot_only]in Sq;try discriminate Sq.
- apply Bool.andb_true_iff in Sq as(Nk & Sb);apply Bool.andb_true_iff in Nk as(Nk & Tk);apply Bool.negb_true_iff in Nk.
split;[exact Sb|split].
+ unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+ intros y sh' v' Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as <-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;apply Bool.andb_true_iff in Tk as(A & B);destruct sh';try discriminate A;destruct sh;try discriminate B;congruence.
- apply Bool.andb_true_iff in Sq as(A & _);auto.
- apply Bool.andb_true_iff in Sq as(A & B);split;[exact B|].
destruct(YleI _ _ _ _ A)as(Fk & Sc).
split;[unfold Ya;rewrite(Ybl key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(YaKV y _ Sc _ _ None H Logic.I)as Ss;unfold YH3 in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A & B);destruct(negb _);auto. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as(Sq & Ku & Tu);cbn[slot_only]in Sq.
destruct(YyK key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(YamU key e off u base Fo Ku)in D;injection D as <-.
unfold Ydd5 in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+ apply Bool.andb_true_iff in S as(Sv & Le);apply N.leb_le in Le.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(YcAl u v val Sv V)as(w & ->);apply Ydfl;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
+ destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(Ycne sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1 & L2);apply N.leb_le in L1,L2.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616 in *;lia).
cbn[eval]in V;pose proof(YfZo val sh n(Tu m sh val Tm V)Fw)as Ln.
apply Ydfl;rewrite Fo',Ln;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as(Sq & _);discriminate Sq.
Qed.
 
Lemma YlUC(ps:list(varname*shape))(vs:list(panSem.v 64))x v:LIST_REL(fun p a=>snd p=shape_of a)ps vs ->
List.In(x,v)(ZIP(List.map fst ps,vs)) ->exists sh,List.In(x,sh)ps /\shape_of v=sh.
Proof.
induction 1 as[|p a ps vs Hp R IH];cbn[ZIP List.map List.In];[intros[]|].
intros[E|In];[injection E as <- <-;exists(snd p);destruct p;cbn in *;split;[left;reflexivity|congruence]|].
destruct(IH In)as(sh & I & S);exists sh;split;[right;exact I|exact S].
Qed.
Lemma YfT8 {F}(s:state 64 F)f(vs:list(panSem.v 64))b(ls:fmap varname(panSem.v 64))rt ps b0 rt0:code s=Yi ->FLOOKUP Yi f=Some(ps,(b0,rt0)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall x(v:panSem.v 64),FLOOKUP ls x=Some v ->exists sh,List.In(x,sh)ps /\shape_of v=sh.
Proof.
intros C T L x v Fx;unfold lookup_code in L;rewrite C,T in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as _ <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B.
rewrite FLOOKUP_FUPDATE_LIST in Fx;destruct(ALOOKUP _ x)as[w|]eqn:Al in Fx;[injection Fx as <-|discriminate Fx].
apply ALOOKUP_In in Al;apply in_rev in Al;exact(YlUC _ _ _ _ B Al).
Qed.
 
Definition Yh4W:=match FLOOKUP Yi(strlit "child_message")with Some e=>e|None=>([],(panLang.Skip,One))end.
Definition YdnA:=Eval vm_compute in fst Yh4W.
Definition cm_tab:=YdnA++[(strlit "stat",One)].
Definition cm_pm:exp 64:=match Yh guestFn_child_message with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YcLA:prog 64:=match Yh guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ r)=>r|_=>panLang.Skip end.
Example cm_shape:FLOOKUP Yi(strlit "child_message")=Some(YdnA,(Yh guestFn_child_message,One)) /\
Yh guestFn_child_message=Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YcLA) /\
slot_only(strlit "m")cm_tab 176 YcLA=true /\tab_find cm_tab(strlit "m")=None /\tab_find cm_tab(strlit "pm")=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yh41 x sh sh':tab_find cm_tab x=Some sh ->List.In(x,sh')YdnA ->sh'=sh.
Proof.
intros T I;unfold YdnA in I;cbn[List.In]in I.
repeat(destruct I as[E|I];[injection E as <- <-;vm_compute in T;injection T as <-;reflexivity|]);destruct I.
Qed.
Theorem YfC7 {F}(s:state 64 F)args q ls rt a:code s=Yi ->entry_call s(strlit "child_message")args q ls rt ->
YcYp s a ->YeI q(set_locals ls(dec_clock s))a.
Proof.
intros C Entry(fp & sp & Fp & Sp & Ord & Out).
destruct cm_shape as(T & Sh & Sl & Nm & Np).
pose proof Entry as(vs & _ & L & _).
pose proof(YfT8 s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Hq _ _;subst q.
set(e:=set_locals ls(dec_clock s)).
assert(Ce:code e=Yi)by exact C.
change(YeI(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YcLA))e a).
assert(Main:forall q u,reached(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YcLA))e q u ->is_store q=true ->
exists body en,reached body en q u /\YeI body en a).
{ intros q u R Sq.
destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(q1 & u1 & E1 & R1)];[discriminate Sq|].
inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(<- & <-)|(q2 & u2 & E2 & R2)];[discriminate Sq|].
inversion E2;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
pose proof Ent as(vs' & _ & L' & _);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=Yi),YgqD in L'.
destruct(_ && _)%bool in L';[|discriminate L'];injection L' as <- _ _.
eexists _,_;split;[exact R2|].
apply(YjKn _ fp sp a);[exact C|exact Sp|exact Fp|exact Ord|exact Out].
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs' & _ & L' & _);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=Yi),YgqD in L'.
destruct(_ && _)%bool in L';[|discriminate L'];injection L' as <- <- _.
match type of Bv0 with evaluate(_,?st)=_=>destruct(YfpO st _ fp sp _ C Sp Fp Ord Bv0)as(m & -> & Lm & Hm & _)end.
eexists _,_;split;[exact R2|].
apply(YleR(strlit "m")cm_tab 176 YcLA Sl _ m a).
+ unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+ intros x sh v Tx Fx;unfold set_var in Fx;cbn[set_locals locals]in Fx;rewrite !FLOOKUP_UPDATE in Fx.
destruct(decide _)as[<-|_];[rewrite Nm in Tx;discriminate Tx|].
destruct(decide _)as[<-|_];[rewrite Np in Tx;discriminate Tx|].
destruct(Shp x v Fx)as(sh' & I & S);rewrite S;exact(Yh41 x sh sh' Tx I).
+ pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in *;lia.
+ lia. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
End QHn.

Module QkK.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao.
Import Parameters.
Import alignment.
Import list.
Import alist.
Import QvP QGY Qcw QkI QpI QF2 QGQ QHn.
Import Qrf Qmh QB6 Qiq.
 
Lemma Ydiw {F} W(r0:prog 64)(s0:state 64 F)root start ok:(forall f,ok f=true ->W f=false) ->
Yaoz(fun p w=>reached r0 s0 p w /\reached_av W root start p w)ok.
Proof.
intros Ok p s q u(R & A)E Dc Cc;split;[exact(reached_child _ _ _ _ _ _ R E)|].
destruct p;try(apply(YhFB W root start _ _ _ _ A E);intros f a H;cbn[YJ]in H;destruct H;fail).
- eapply(YbCw W);[exact A|exact E|split;reflexivity|apply Ok;eapply Cc;reflexivity].
- destruct(Dc _ _ _ _ _ eq_refl)as[->|Okf];[exact(YhFA W root start _ _ _ _ _ _ _ A E)|].
eapply(YbCw W);[exact A|exact E|split;reflexivity|exact(Ok _ Okf)].
Qed.
 
Theorem YefP {F} W root(start:state 64 F)p tr st f args pc ls rt rec:code start=Yi ->
(forall g,W g=true ->neutral g=true) ->forallb(YaE(w_call W)YlE)(functions guestAst)=true ->
YaoP W root start ->YaIt W root start ->
reached_av W root start p st ->W f=false ->neutral f=true ->YJ p f args ->YJ tr f args ->entry_call st f args pc ls rt ->
excludes_site YB3 neutral tr=true ->check_live false tr=true ->YpF tr ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->YdS(w2n rec)(globals st) ->
Y4h pc(set_locals ls(dec_clock st)).
Proof.
intros C0 Wn Tab ResA Sum Ap Wf N Here Htr Entry Xs Lv Sf Cc O.
pose proof(YN _ _ C0 _ _(Y2I _ _ _ _ _ Ap))as Cs.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
pose proof(YbCw W root start _ _ _ _ _ _ Ap Edge Here Wf)as Ae.
apply(YhUd W tr st f args pc ls rt rec Cs Wn Tab N Htr Entry Xs Lv Sf Cc O(YgUh W root start _ _ ResA Ae)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' ev c Ev Cc' Fr B O' Mc.
exact(Sum p' s' g args' q ls' rt'(YbT7 W root start _ _ p' s' Ae Ap')Wg Here' Entry' rec ev c Ev Cc' Fr B O' Mc).
Qed.
 
Definition Yhm8:list funname:=List.map strlit["child_message";"memzero";"msg_new_scratch";"memcpy";"htab_new";"node_new_hashed";
"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy";"htab_new_scratch";"lst_new_scratch"].
Definition in_wn(g:funname):bool:=existsb(fun h=>bool_decide(h=g))Yhm8.
Ltac wstep Wl:=let g:=fresh "g" in let a:=fresh "a" in let Wg:=fresh "Wg" in let H:=fresh "H" in let Ne:=fresh "Ne" in
intros(g & a & ? & ? & Wg & H & _ & _ & Ne);cbn[YJ]in H;
first[contradiction|exact(Ne eq_refl)|(destruct H as[?E _];subst;let Hl:=fresh in pose proof(Wl _ Wg)as Hl;vm_compute in Hl;discriminate Hl)].
 
Definition YfQq:list funname:=map strlit["op_dispatch";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";
"op_create";"op_create2";"generic_call";"generic_create"].
Definition Y5p(f:funname):bool:=existsb(fun g=>bool_decide(g=f))YfQq.
Definition plain_call f args:prog 64:=panLang.Call(Some(None,None))f args.
Definition YPv f args:bool:=excludes_site YB3 neutral(plain_call f args) && check_live false(plain_call f args).
Definition YdsW(d:option(varkind*varname)):bool:=match d with None=>true | Some(Local,_)=>true | _=>false end.
 
Inductive phase:=Off|P1|P2|P3.
Definition cmk:=strlit "child_mark".
Definition cmmk:=strlit "child_mem_mark".
Definition cmv:=strlit "cm".
Definition YgrC(args:list(exp 64)):bool:=match args with[]=>true|_=>false end.
Definition launch_args(args:list(exp 64)):bool:=match args with
|[Var Local a;panLang.Const k;Var Local x;Var Local y;_;_;_;_]=>bool_decide(a=cmv) &&negb(bool_decide(k=n2w 0)) &&bool_decide(x=cmk) &&bool_decide(y=cmmk)|_=>false end.
Fixpoint disp_ok(ph:phase)(p:prog 64):bool:=match ph with
| P1=>match p with DecCall k One f args q=>bool_decide(k=cmmk) &&bool_decide(f=strlit "frame_mem_mark") &&YgrC args &&YPv f args &&disp_ok P2 q|_=>false end
| P2=>match p with DecCall k One f args q=>bool_decide(k=cmv) &&bool_decide(f=strlit "child_message") &&YPv f args &&disp_ok P3 q|_=>false end
| P3=>match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)=>bool_decide(f=strlit "start_child") &&launch_args args|_=>false end
| Off=>match p with
| panLang.Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
| panLang.Store _ _=>negb(mark_store p)
| Dec _ _ _ b=>disp_ok Off b
| Seq a b|If _ a b=>disp_ok Off a && disp_ok Off b
| panLang.Call(Some(d,h))f args=>YdsW d &&negb(bool_decide(f=strlit "start_child")) &&negb(cm_w f) &&(Y5p f || YPv f args) &&
match h with None=>true | Some(tag,(_,hb))=>bool_decide(tag=evm_tag) && disp_ok Off hb end
| DecCall k sh f args b=>if bool_decide(k=cmk)then(match sh with One=>true|_=>false end) &&bool_decide(f=strlit "scratch_mark") &&YgrC args &&YPv f args &&disp_ok P1 b
else(Y5p f || YPv f args) &&negb(cm_w f) && disp_ok Off b
| _=>false end end.
Example disp_table:forallb(fun d=>negb(Y5p(fst d)) || disp_ok Off(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_keys:cmmk<>cmk /\cmv<>cmk /\cmv<>cmmk.
Proof. repeat split;intro H;inversion H. Qed.
Lemma YfC6 {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "child_message")args b ls rt ->
b=Yh guestFn_child_message.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
assert(T:exists ps,FLOOKUP Yi(strlit "child_message")=Some(ps,(Yh guestFn_child_message,One)))by(eexists;vm_compute;reflexivity).
destruct T as(ps & T);rewrite T in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.




Lemma YeoZ {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->Y5p f=true ->disp_ok Off b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof disp_table as All;rewrite forallb_forall in All.
pose proof(All _(QnV.guest_table_in f _ T))as Ok;cbn[fst snd]in Ok;rewrite A in Ok;exact Ok.
Qed.


Lemma YdMf f args:YpF(plain_call f args).
Proof. intros k In;reflexivity. Qed.
Section Disp.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Definition YGq(s:state 64 F):=exists rec ev,Yvz s base oev ocont rec ev /\YdS(w2n rec)(globals s).
 
Definition Yawt(s:state 64 F)(rec c v m:word 64):=Ya s cmk c /\Ya s cmmk v /\Ya s cmv m /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n v<=w2n m /\w2n m+176<=w2n c /\w2n c<=w2n rec.
Definition YaRY(e:state 64 F)(m v:word 64):=mapped e /\Ybd e /\scratchStart<=w2n v.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.
Lemma Y5z(s t:state 64 F):memory t=memory s ->globals t=globals s ->YGq s ->YGq t.
Proof.
intros M G(rec & ev & P & O);exists rec,ev;split;[exact(YIF s t _ _ _ _ _ M G P)|unfold YdS in *;rewrite G;exact O].
Qed.
Lemma GlR p w:reached root start p w ->Yuq Yn9 w.
Proof. intros P;exact(proj1(YasM Yn9 guest_sizes_good root start p w C0 Dr Gs P)). Qed.
Lemma EsR p w:reached root start p w ->YJK w.
Proof. intros P;destruct Es as(y & Gy & Sy);destruct(Ya7L root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. Qed.
Lemma Ycs0 p(s:state 64 F)f args pc ls rt o u:reached root start p s ->YJ p f args ->
YPv f args=true ->entry_call s f args pc ls rt ->YGq s ->
Y4h pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YGq u.
Proof.
intros At Here Ok Entry(rec & ev & P & O)ResC Run Out.
pose proof(YN _ _ C0 _ _ At)as Cs.
unfold YPv in Ok;apply Bool.andb_true_iff in Ok as(Xc & Lc).
assert(N:neutral f=true)by(cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
destruct neutral_frame_globals as(Gev & Gcc).
pose proof(YQa root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:YVU pc=true).
{ unfold YVU;rewrite(Yzm(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);
exact(Yzm(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs & _ & L & _).
pose proof(proj2(YaNJ Yn9 guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(Yeh mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
destruct(YagG pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR _ _ Rb)(EsR _ _ Rb)
(YIF s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResC Run)as(Pu & _).
exists rec,ev;split;[exact Pu|].
assert(Synth:exists r' u',evaluate(plain_call f args,s)=(r',u') /\Y5D r' /\globals u'=globals u).
{ destruct Entry as(vs' & A & L' & T);unfold plain_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L'.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,Run.
destruct Out as[(v & -> & Sh)|(v & ->)].
- rewrite Sh,(proj2(bool_decide_spec(rt=rt))eq_refl);cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]].
- cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]]. }
destruct Synth as(r' & u' & Run' & Hr & Gu).
pose proof(YXc(plain_call f args)s u'(w2n rec)r' Cs Xc Lc(YdMf f args)O Run' Hr)as Ou.
unfold YdS in *;rewrite <-Gu;exact Ou.
Qed.
Example neutral_cm:forallb(fun g=>cm_w g || Ybpi g)Ygrj=true /\Ybpi(strlit "start_child")=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjLQ f:neutral f=true ->cm_w f=false ->Ybpi f=true.
Proof.
intros N Wc;unfold neutral in N;apply existsb_exists in N as(g & In & E);apply bool_decide_spec in E;subst g.
pose proof(proj1 neutral_cm)as T;rewrite forallb_forall in T;pose proof(T f In)as H;rewrite Wc in H;exact H.
Qed.

 
Lemma YfEM(st:state 64 F)args q ls rt c fv rec:code st=Yi ->entry_call st(strlit "child_message")args q ls rt ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->
w2n fv<=w2n c ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->w2n c<=w2n rec ->
Y4h q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Cc Le.
assert(N:neutral(strlit "child_message")=true)by(vm_compute;reflexivity).
assert(Sum:forall a rec' ev',FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->w2n rec'+104<=w2n ev' ->YJj rec' ev' a ->
YeI q(set_locals ls(dec_clock st))a).
{ intros a rec' ev' Cc' B Ma;rewrite Cc in Cc';injection Cc' as <-.
apply(YfC7 st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|right]]].
unfold YJj,YaLb in Ma;lia. }
split.
- intros dst_e val_e u dst v rec' ev' R _ _ Ev Cc' Fr B D V a Ma.
destruct(Yb4c st _ args q ls rt _ u C N Entry R)as(_ & Gc);rewrite Gc in Cc'.
exact(proj1(Sum a rec' ev' Cc' B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev' R Ev Cc' Fr B D a Ma.
destruct(Yb4c st _ args q ls rt _ u C N Entry R)as(_ & Gc);rewrite Gc in Cc'.
exact(proj2(Sum a rec' ev' Cc' B Ma)_ _ _ _ R D).
Qed.
Definition continues {a}(r:option(result a)):=r=None \/(exists v,r=Some(panSem.Return v)) \/(exists v,r=Some(Exception evm_tag v)).
Ltac fis H:=refine(Y5z _ _ _ _ H);reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v & D)|(v & D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Definition phase_ok(ph:phase)(s:state 64 F):Prop:=match ph with
| Off=>True
| P1=>exists rec c,Ya s cmk c /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\w2n c<=w2n rec
| P2=>exists rec c v,Ya s cmk c /\Ya s cmmk v /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n c<=w2n rec
| P3=>exists rec c v m,Yawt s rec c v m end.
Lemma upd_ne(l:fmap varname(v 64))x y val:x<>y ->FLOOKUP(l |+ (x,val))y=FLOOKUP l y.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma upd_eq(l:fmap varname(v 64))x val:FLOOKUP(l |+ (x,val))x=Some val.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma Yggn args:launch_args args=true ->exists k a4 a5 a6 a7,k<>n2w 0 /\
args=[Var Local cmv;panLang.Const k;Var Local cmk;Var Local cmmk;a4;a5;a6;a7].
Proof.
intro T;destruct args as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7[|a8 r]]]]]]]]];
repeat(cbn[launch_args]in T;match type of T with context[match ?x with _=>_ end]=>is_var x;destruct x end);try discriminate T.
apply Bool.andb_true_iff in T as(T & Y);apply Bool.andb_true_iff in T as(T & X);apply Bool.andb_true_iff in T as(A & K).
apply bool_decide_spec in A,X,Y;apply Bool.negb_true_iff in K.
subst;exists w,a4,a5,a6,a7;split;[intro E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K|reflexivity].
Qed.
Lemma YgpZ {A B}(f:A->option B)x0 x1 x2 x3 xs y0 y1 y2 y3 ys:extra.OPT_MMAP f(x0::x1::x2::x3::xs)=Some(y0::y1::y2::y3::ys) ->
f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2 /\f x3=Some y3.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2),(f x3),(extra.OPT_MMAP f xs);intro H;try discriminate H;injection H as -> -> -> -> ->;auto. Qed.
 
Lemma Yhap(st:state 64 F)args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->
reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->
YGq st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->YGq u.
Proof.
intros At Aa La I(rec0 & c & v & m & Lf)E Out.
pose proof(YN _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as <- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(Yday st args b ls rt Cs Entry)as(-> & a & k' & c' & d & x & f & g & h & A' & Cm & Kd & M48 & M56 & Sc).
destruct(Yggn args La)as(k & a4 & a5 & a6 & a7 & Nz & ->).
destruct(YgpZ _ _ _ _ _ _ _ _ _ _ _ A')as(E0 & E1 & E2 & E3);cbn[eval]in E0,E1,E2,E3.
destruct Lf as(Hc & Hv & Hm & Cc0 & Sp & Fp & L1 & L1' & L2).
unfold Ya in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as <-;injection E1 as <-;injection E2 as <-;injection E3 as <-.
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & _);rewrite Cc0 in Cc;injection Cc as <-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))
as(Me & Ew & L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(YQa root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(YaNJ Yn9 guest_sizes_good st _ vs _ ls rt Cs L)as(Gse & Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w /\reached_av W root start q w).
assert(ClS:Yaoz RrS fs_ok)by(apply Ydiw;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(Yh guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(YbCw W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->YVU q=true ->excludes_site YB3 neutral q=true ->check_live false q=true ->YpF q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->YdS(w2n rc)(globals w) ->Y4h q w)
by(intros zq zw zr ZH;exact(YcQW W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
destruct(evaluate(Yh guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;noc2 Out|];injection E as <- <-.
destruct(marked_start_child_R RrS ClS(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3
(YIF st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child & recn & _ & Pn & On).
fis(ex_intro(fun r=>exists e,Yvz v1 base oev ocont r e /\YdS(w2n r)(globals v1))recn(ex_intro _ child(conj Pn On))).
- injection E as <- <-;destruct Out as[D|[D|[(w & D)|(w & D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_R RrS ClS(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev Cs Qs Ds Gse Ese SubS R0S Me
(YIF st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(Pn & On).
fis(ex_intro(fun r=>exists e,Yvz v1 base oev ocont r e /\YdS(w2n r)(globals v1))rec0(ex_intro _ ev(conj Pn On))).
Qed.
Lemma YaCB p(s:state 64 F)q u:(forall g a,~YJ p g a) ->~YaG0 W p s q u.
Proof. intros N(g & a & ls & rt & _ & H & _);exact(N g a H). Qed.
Lemma YeLl p(s:state 64 F)q u f l:YJ p f l ->W f=false ->~YaG0 W p s q u.
Proof.
intros Here Ncm(g & a & ls & rt & Wg & H & _);destruct p;cbn[YJ]in Here,H;try contradiction;
destruct Here as[-> _];destruct H as[<- _];rewrite Ncm in Wg;discriminate Wg.
Qed.
Lemma YbuZ k sh f a tl(s:state 64 F)u:~YaG0 W(DecCall k sh f a tl)s tl u.
Proof. intros(g & b & ls & rt & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Lemma YgrG d tag key h f a(s:state 64 F)u:~YaG0 W(panLang.Call(Some(d,Some(tag,(key,h))))f a)s h u.
Proof. intros(g & b & ls & rt & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Ltac dcall_pre E Cn A L Ck Entry:=
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as <- _;noc Cn];
destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as <- _;noc Cn];
destruct(clock _=?0)eqn:Ck;[injection E as <- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
Theorem Ydsm(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->YGq(snd x) ->phase_ok ph(snd x) ->
forall r t,evaluate x=(r,t) ->continues r ->YGq t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(YN _ _ C0 _ _ At)as Cs.
assert(Desc:forall ph' q u,child_run p st q u ->~YaG0 W p st q u ->disp_ok ph' q=true ->YGq u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->YGq v).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(YLd _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
 
assert(Callee:forall f l pc ls rt o u,YJ p f l ->entry_call st f l pc ls rt ->
(Y5p f=true \/YPv f l=true) ->cm_w f=false ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YGq u).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:YGq(set_locals ls(dec_clock st)))by fis I.
destruct Which as[Dp|Nc].
- pose proof(YeoZ st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(YeLl _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YPv in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:Y4h pc(set_locals ls(dec_clock st))).
{ destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(YfhA W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold YPv in Nc;apply Bool.andb_true_iff in Nc as(Xc & Lc).
exact(YefP W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdMf f l)Cc O). }
exact(Ycs0 p st f l pc ls rt o u At Here Nc Entry I ResC Run Out). }
destruct ph.
-  
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[disp_ok]in K;try discriminate K.
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;exact I.
+   rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
pose proof(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply YaCB;intros ? ? H;exact H)K ltac:(fis I)Logic.I _ _ B Cn)as Iu.
fis Iu.
+   destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as <- <-;[|noc Cn].
fis I.
+   rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as <- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as <- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _ <-|injection E as <- _;noc Cn].
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(YaN6 st base rec ev(YaCn st base rec ev Chain))as(B & R).
exists rec,ev;split;[|exact O].
apply(Ycsk st _ base oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn[memory set_memory];refine(YBi a _ _ _ _ _ _ Sm).
destruct(YaHu ea eb)eqn:G.
* exact(Ycsj st ea eb rec ev dst val a(GlR _ _ At)(EsR _ _ At)G Ev R B D Vv(YeIz rec ev a B Cell)).
* apply Bool.negb_true_iff in K.
exact(proj1 ResA ea eb st dst val rec ev Aa G K Ev Cc R B D Vv a Cell).
+   apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
* injection E as <- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YaCB;intros ? ? H;exact H)K1 I Logic.I _ _ L Cn).
* exact(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply YaCB;intros ? ? H;exact H)K2(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YaCB;intros ? ? H;exact H)K1 I Logic.I _ _ L(or_introl eq_refl))Logic.I _ _ E Cn).
+   apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply YaCB;intros ? ? H;exact H)K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply YaCB;intros ? ? H;exact H)K2 I Logic.I _ _ E Cn)].
+   destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K & Kh);apply Bool.andb_true_iff in K as(K & Which);apply Bool.andb_true_iff in K as(K & Ncm);apply Bool.andb_true_iff in K as(Dl & _);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:Y5p f=true \/YPv f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
* destruct(negb _)eqn:Sh in E;[injection E as <- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Iu.
destruct d as[[[]xx]|];cbn[YdsW]in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[fis Iu|noc Cn].
-- injection E as <- <-;fis Iu.
* destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++ apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;noc Cn].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply YgrG)Khb ltac:(fis Iu)Logic.I _ _ E Cn).
++ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & _);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(Y5z u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+   dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
*  
apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Sh1 & Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yctu st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu & Sp).
destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct O as(fp & sp & Fg & Sg & _ & Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold Ya;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(fis Iu)Ph1 _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(Y5z u _ _ _(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
* apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(Which & Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:Y5p f=true \/YPv f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(fis Iu)Logic.I _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(Y5z u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+   rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as <- _;noc Cn);destruct(_ && _)%bool;injection E as _ <-;fis I.
+   rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as _ <-;fis I.
-  
destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yctu st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu & Fp).
destruct Ph as(rec & c & Hc & Cc & Sp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & _);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1 & _).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold Ya in *;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(fis Iu)Ph2 _ _ Tail Cn)as Iz.
fis Iz.
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(Y5z u _ _ _(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
-  
destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(YfC6 st l b ls rt Cs Entry)as Hb.
assert(ResCM:Y4h b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
pose proof I as(rec'' & ev'' & P'' & fp'' & sp'' & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
exact(YfEM st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le). }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Ycs0 _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
subst b.
destruct(YOX(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m & -> & Lv & Lm & Gu).
destruct launch_keys as(K1 & K2 & K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold Yawt,Ya in *;cbn[set_var set_locals locals globals];rewrite Gu;cbn[set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|
split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(fis Iu)Ph3 _ _ Tail Cn)as Iz.
fis Iz.
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(Y5z u _ _ _(Ycs0 _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
-  
destruct p;cbn[disp_ok]in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;
destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs & La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply YaCB;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+ injection E as <- <-;exact(Yhap st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+ pose proof(Yhap st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Iu.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u1 e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as <- <-;[fis Iu|noc Cn].
Qed.
End Disp.
End QkK.

Module QEN.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 Qmc QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab.
Import Parameters.
Import alignment.
 
Definition Y8X:=match Yh guestFn_run_frames with Dec _ _ _(Seq(While _ b)_)=>b | _=>panLang.Skip end.
Definition YaZv:exp 64:=panLang.Cmp NotEqual(Var Local(strlit "go"))(panLang.Const(n2w 0)).
Definition YaDR:=match Y8X with Dec _ _ _(Seq a _)=>a | _=>panLang.Skip end.
Definition rf_fin:=match Y8X with Dec _ _ _(Seq _ b)=>b | _=>panLang.Skip end.
Definition Ya8O:exp 64:=panLang.Cmp Equal(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 16)]))(panLang.Const(n2w 0)).
Definition Yax7:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Definition YaRm(v:string):prog 64:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit v)].
Definition rf_pop:prog 64:=Dec(strlit "err2")One(panLang.Const(n2w 0))
(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YaRm "err2"))))(strlit "finish_child")[]).
Definition YaZu:prog 64:=Seq exit_ev(Seq YfVD(Assign Local(strlit "go")(panLang.Const(n2w 0)))).
Example run_frames_shape:
Yh guestFn_run_frames=Dec(strlit "go")One(panLang.Const(n2w 1))(Seq(While YaZv Y8X)(panLang.Return(panLang.Const(n2w 0)))) /\
Y8X=Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YaDR rf_fin) /\
rf_fin=If(panLang.Cmp NotEqual(Var Local(strlit "done"))(panLang.Const(n2w 0)))(Seq panLang.Skip(Seq Yax7(If Ya8O YaZu rf_pop)))panLang.Skip.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rf_checks:disp_ok Off YaDR=true /\YPv(strlit "frame_epilogue")[]=true /\
YPv(strlit "frame_exception")[Var Local(strlit "err2")]=true /\keeps_local(strlit "go")YaDR=true /\
YVU(YaRm "err2")=true /\decls_good Yn9(YaRm "err2")=true /\excludes_site mark_store neutral(YaRm "err2")=true /\
YVU Yax7=true /\decls_good Yn9 Yax7=true /\excludes_site mark_store neutral Yax7=true /\
excludes_site YB3 neutral Yax7=true /\check_live false Yax7=true /\
excludes_site YB3 neutral(YaRm "err2")=true /\check_live false(YaRm "err2")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint no_bc(p:prog 64):bool:=match p with
| panLang.Break|panLang.Continue=>false
| Dec _ _ _ b|DecCall _ _ _ _ b=>no_bc b
| Seq a b|If _ a b=>no_bc a && no_bc b
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_bc b
| _=>true end.
Theorem YjMI {F}(x:prog 64*state 64 F):no_bc(fst x)=true ->
forall r t,evaluate x=(r,t) ->r<>Some panSem.Break /\r<>Some panSem.Continue.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros K r t E.
assert(Desc:forall q u,child_run p st q u ->no_bc q=true ->forall rr v,evaluate(q,u)=(rr,v) ->rr<>Some panSem.Break /\rr<>Some panSem.Continue).
{ intros q u Step Kq rr v Ev;exact(IH(q,u)(YLd _ _ _ _ Step)Kq rr v Ev). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;cbn[no_bc]in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- _;split;discriminate].
- destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;split;discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;split;discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;split;discriminate).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;split;discriminate).
destruct(negb _)eqn:Z;[|injection E as <- _;split;discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[[]|];try(injection E as <- _;split;discriminate);
try exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B ltac:(auto))K _ _ E).
all:exfalso;exact(proj1(Desc _ _(while_body_run _ _ _ _ G Nz C)ltac:(destruct p;reflexivity||exact K)_ _ B)eq_refl).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;split;discriminate).
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- _;split;discriminate.
+ destruct o as[[dst[[label[binding body]]|]]|];try(injection E as <- _;split;discriminate).
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- _;split;discriminate].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- _;split;discriminate].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;split;discriminate].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try(injection E as <- _;split;discriminate).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;split;discriminate];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail).
Qed.
Example rf_loop_no_bc:no_bc Y8X=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Y8X YaDR rf_fin.
Lemma cmp_eval {F}(s:state 64 F)c a b v:eval s(panLang.Cmp c a b)=Some v ->
exists x y,eval s a=Some(ValWord x) /\eval s b=Some(ValWord y) /\v=ValWord(if word_cmp c x y then n2w 1 else n2w 0).
Proof.
cbn[eval];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
intros E;injection E as <-;exists x,y;auto.
Qed.
Lemma YeuZ {F}(s:state 64 F)base rec ev:framed_chain s base rec ev ->Yj s base 16=panSem.Word(n2w 0).
Proof. intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[exact K|exact IH]. Qed.
Import QpI QF2 Qrf Qmh Qiq QAF QEs.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.
Definition go_key:=strlit "go".
Lemma Yeut(p:prog 64)(s t:state 64 F)r:reached root start p s ->reached_av W root start p s ->excludes_site(w_call cm_w)Ybpi p=true ->
YVU p=true ->decls_good Yn9 p=true ->
excludes_site mark_store neutral p=true ->excludes_site YB3 neutral p=true ->check_live false p=true ->YpF p ->
YGq base oev ocont s ->evaluate(p,s)=(r,t) ->Y5D r ->YGq base oev ocont t.
Proof.
intros At Aa Xc Fn Dg Xm Xs Lv Ds(rec & ev & P & O)Run Hr.
pose proof(GlR root start C0 Dr Gs _ _ At)as Gl;pose proof(EsR root start Es _ _ At)as Em.
pose proof(YN _ _ C0 _ _ At)as Cs.
pose proof(YcQW W root start C0 Wn Tab ResA MSum p s rec Aa Fn Xs Lv Ds(proj1(proj2 P))O)as ResP.
pose proof(YagG p s s t p r base oev ocont rec ev Cs(Y0a root start p s C0 Qr At)(reached_root _ _)Fn Dg Xm Gl Em P ResP Run)as Hp;destruct Hp as(Pt & _).
exists rec,ev;split;[exact Pt|exact(YXc p s t(w2n rec)r(YN _ _ C0 _ _ At)Xs Lv Ds O Run Hr)].
Qed.
Lemma Yefx f args d h:YdsW d=true ->(forall k,List.In k YHv ->match h with Some(_,(_,b))=>keeps_key k(fun _=>true)b | None=>true end=true) ->
YpF(panLang.Call(Some(d,h))f args).
Proof.
intros Dl Hb k In;cbn[keeps_key];destruct d as[[[]x]|];cbn in Dl;try discriminate Dl;cbn;
destruct h as[[e[x' b]]|];[rewrite(Hb k In);reflexivity|reflexivity|rewrite(Hb k In);reflexivity|reflexivity].
Qed.
Lemma YiFZ(y u:state 64 F)rec ev:Yvz y base oev ocont rec ev ->Yj y rec 16=panSem.Word(n2w 0) ->
evaluate(YaZu,y)=(None,u) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0)).
Proof.
intros P K E;unfold YaZu in E.
pose proof(YIP _ _ _ _ _ E)as H;destruct H as[(r' & Er & _)|(z1 & A1 & E2)];[discriminate Er|].
pose proof(YIP _ _ _ _ _ E2)as H;destruct H as[(r' & Er & _)|(z2 & A2 & E3)];[discriminate Er|].
pose proof(YliY y z1 z2 base oev ocont rec ev(YjDf y base oev ocont rec ev P)K A1 A2)as Hx;destruct Hx as(_ & Ev & Cc & _).
rewrite evaluate_eqn in E3;cbn[evaluate_body eval]in E3;destruct(is_valid_value _ _ _ _);[injection E3 as <-|discriminate E3].
cbn[set_kvar set_var set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
unfold go_key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
Lemma YfX7:FLOOKUP Yi(strlit "finish_child")=Some([],(Yh guestFn_finish_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykbg(y u:state 64 F)rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->Yvz y base oev ocont rec ev ->
YdS(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->YGq base oev ocont u.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_ & _ & _ & _ & Fh & Dh & Xh & _ & _ & _ & _ & _ & Sh0 & Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y |+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YaRm "err2"))))(strlit "finish_child")[])y0)
by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(YN _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn[evaluate_body extra.OPT_MMAP]in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists[];auto).
assert(Eb:b=Yh guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,YfX7 in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(YQa root start y0 _ _[]_ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(YaNJ Yn9 guest_sizes_good y0 _[]_ ls rt Cy0 L)as(Gf & Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w /\reached_av W root start q w).
assert(ClF:Yaoz RrF fs_ok)by(apply Ydiw;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(YbCw W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->YVU q=true ->excludes_site YB3 neutral q=true ->check_live false q=true ->YpF q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->YdS(w2n rc)(globals w) ->Y4h q w)
by(intros zq zw zr ZH;exact(YcQW W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
assert(Pe:Yvz(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(YIF y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:YdS(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(Yh guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as <-.
pose proof(marked_finish_child_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev & parent & Pz & Oz & _).
exists prev,parent;split;[refine(YIF z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_ && _)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' & ev' & Pz & Oz).
assert(Rh:reached root start(YaRm "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))
by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
assert(Ih:YGq base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(YIF z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(Yeut _ _ _ None Rh Rha ltac:(vm_compute;reflexivity)Fh Dh Xh Sh0 Lh(Yefx _ _ None None eq_refl(fun _ _=>eq_refl))Ih B I)as Iz.
destruct Iz as(r1 & e1 & Pz1 & Oz1);exists r1,e1;split;[refine(YIF z _ _ _ _ _ _ _ _ Pz1);reflexivity|exact Oz1].
Qed.
Lemma YkSt(s u:state 64 F):reached root start Y8X s ->reached_av W root start Y8X s ->YGq base oev ocont s ->evaluate(Y8X,s)=(None,u) ->
(YGq base oev ocont u /\FLOOKUP(locals u)go_key=FLOOKUP(locals s)go_key) \/
(FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0))).
Proof.
intros R Ra I E;destruct run_frames_shape as(_ & Hl & Hf).
destruct rf_checks as(Kd & Ne & Nh & Kgo & Fh & Dh & Xh & Fe & De & Xe & Se & Le & Sh0 & Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq YaDR rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s |+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq YaDR rf_fin)s1)
by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:YGq base oev ocont s1)by(refine(Y5z base oev ocont s _ _ _ I);reflexivity).
assert(Go1:FLOOKUP(locals s1)go_key=FLOOKUP(locals s)go_key)by exact(YgK s(strlit "done")(ValWord(n2w 0))go_key ltac:(unfold go_key;discriminate)).
pose proof(YIP _ _ _ _ _ B)as H;destruct H as[(r' & Er & _)|(y1 & A1 & B2)];[discriminate Er|].
assert(Rd:reached root start YaDR s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(Ydsm root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(YaDR,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(YeV go_key(YaDR,s1)Kgo None y1 A1(or_introl eq_refl))as Gy1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:(YGq base oev ocont u1 /\FLOOKUP(locals u1)go_key=FLOOKUP(locals y1)go_key) \/
(FLOOKUP(globals u1)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u1)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u1)go_key=Some(ValWord(n2w 0)))).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
-  
pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YIP _ _ _ _ _ B2)as H;destruct H as[(r' & Er & Sk)|(y1' & Sk & B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
assert(Rb2:reached root start(Seq Yax7(If Ya8O YaZu rf_pop))y1)
by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq Yax7(If Ya8O YaZu rf_pop))y1)
by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(YIP _ _ _ _ _ B3)as H;destruct H as[(r' & Er & _)|(y2 & A2 & B4)];[discriminate Er|].
assert(Re:reached root start Yax7 y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(Yeut _ _ _ None Re Rea ltac:(vm_compute;reflexivity)Fe De Xe Se Le(Yefx _ _ None None eq_refl(fun _ _=>eq_refl))Iy1 A2 Logic.I)as Iy2.
pose proof(YeV go_key(Yax7,y1)eq_refl None y2 A2(or_introl eq_refl))as Gy2.
assert(Rx:reached root start(If Ya8O YaZu rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec & ev & P2 & O2).
pose proof P2 as(Ev2 & Cc2 & Ch2 & B0 & _).
rewrite evaluate_eqn in B4;cbn[evaluate_body]in B4.
destruct(eval y2 Ya8O)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ YaZu rf_pop _ _ G2)as Step2.
unfold Ya8O in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k & z0 & Lk & Z0 & Wv).
cbn[eval]in Z0;injection Z0 as <-.
destruct(YWb _ _ _ _(YcRX y2 _ _(n2w 16)Cc2)Lk)as(k' & Ek & Kc);injection Ek as <-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+ right.
assert(K0:Yj y2 rec 16=panSem.Word(n2w 0)).
{ cbn[word_cmp]in Wv;destruct(bool_decide(k=n2w 0))eqn:Cmp.
- apply bool_decide_spec in Cmp;subst k;unfold Yj;rewrite Kc;reflexivity.
- subst w2.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Z2;discriminate Z2. }

exact(YiFZ y2 u1 rec ev P2 K0 B4).
+ left.
pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(YeuZ y2 base base ev(YaCn y2 base base ev Ch2))as K16.
unfold Yj in K16;rewrite Kc in K16;injection K16 as ->.
cbn[word_cmp]in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
split;[exact(Ykbg y2 u1 rec ev Rp Rpa P2 O2 NB B4)|].
rewrite(YeV go_key(rf_pop,y2)ltac:(vm_compute;reflexivity)None u1 B4(or_introl eq_refl));exact Gy2.
- left;rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;injection B2 as <-;split;[exact Iy1|reflexivity]. }
destruct Fin as[(Iu & Gu)|(Ev & Cc & Gu)].
- left;split;[refine(Y5z base oev ocont u1 _ _ _ Iu);reflexivity|].
cbn[set_locals locals];destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|]);rewrite Gu,Gy1;exact Go1.
- right;cbn[set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|exact Gu]).
Qed.
 


End Loop.
End QEN.

Module QER.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF LowCells.
Import Parameters.
Import alignment.
Local Opaque Ys7 Ywd YGo YbGK strip_decs ld Y07 YUy.


Import Qmh QlF QjC Qj5 QAF.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(YbxZ _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:Yaoz Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)base oev ocont rec ev ret:
(forall a,low a ->w2n a<scratchStart) ->YaRb low root start ->
code start=Yi ->YoO root=true ->decls_good Yn9 root=true ->Yuq Yn9 start ->
YJK start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->
Yvz s base oev ocont rec ev ->rec<>base ->YdS(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->YVU p=true ->excludes_site YB3 neutral p=true ->check_live false p=true ->YpF p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YdS(w2n rec)(globals w) ->Y4h p w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists prev parent,Yvz t base oev ocont prev parent /\YdS(w2n prev)(globals t) /\w2n ev+280<=w2n prev /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->Yuq Yn9 w)
by(intros p w P;exact(proj1(YasM Yn9 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YJK w).
{ intros p w P;destruct Es as(x & Gx & Sx);pose proof(Ya7L root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YaJR st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YaJR st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YaJR st rec0 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YaJR st rec0 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,Yvz u11 base oev ocont prev parent /\YdS(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev /\low_kept low u11 s).
{ destruct Final as(pr & pa & Pl & Ord & Rest);exists pr,pa;rewrite Gend.
split;[exact(YIF _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq Ys7(Seq Y07(Seq YUy(Seq Ywd
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq Ys7(Seq Y07(Seq YUy(Seq Ywd
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:YdS(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yvz w base oev ocont rec0 ev0)by exact(YIF s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->YJj rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YJj,YaLb;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(Ys7,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Ys7,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y07,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y07,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YUy,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YUy,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(Ywd,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Ywd,a)Nq _ _ Bad x eq_refl)).
 
pose proof(Ydl Ys7 _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Rpre:reached root start Ys7 w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr Ys7 w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YagG Ys7 w w y1 Ys7 None base oev ocont rec0 ev0 Cw(Y0a root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw
(ResF Ys7 w rec0 RrPre Fp SXp SLp YbGI(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1 & Keep1).
pose proof(YaVx low LowH root start w y1 Ys7 None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
assert(Lk:forall key,keeps_local key Ys7=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(YeV key(Ys7,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:Yj y1 rec0 48=panSem.Word m48)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:Yj y1 rec0 56=panSem.Word m56)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
 
pose proof(Ydl Y07 _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(Ydl YUy _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
destruct(YdFM y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)
as(prev' & m48' & m56' & P3 & Gap' & G48' & G56' & L1' & L2' & L3' & Mem3).
rewrite G48 in G48';injection G48' as <-;rewrite G56 in G56';injection G56' as <-.
assert(Ry3:reached root start(Seq Ywd(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(YajQ _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(YajQ _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:YdS(w2n prev')(globals y3)).
{ destruct(YXc Ys7 w y1(w2n rec0)None Cw SXp SLp YbGI ZOw A1 I)as(zfp & zsp & ZF1 & ZS1 & ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq Ywd(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
 
pose proof(Ydl Ywd _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Rpost:reached root start Ywd y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr Ywd y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YagG Ywd y3 y3 y4 Ywd None base oev ocont prev' parent(YN _ _ C0 _ _ Rpost)(Y0a root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3
(ResF Ywd y3 prev' RrPost Fq SXq SLq Ydvc(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4 & _).
pose proof(YaVx low LowH root start y3 y4 Ywd None base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeV _(Ywd,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeV _(Ywd,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(YN _ _ C0 _ _ Ry4)as Cy4.
 
pose proof E15 as E15'.
pose proof(Yp5 _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(Yas6 pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo)y5)
by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(YN _ _ C0 _ _ Ry5)as Cy5.
 
pose proof E16 as E16'.
pose proof(Yp5 _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(YeuO pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start YGo y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr YGo y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:YdS(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:Yvz y6 base oev ocont prev' parent).
{ apply(Ycsk y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
 
pose proof(YagG YGo y6 y6 _ YGo _ base oev ocont prev' parent(YN _ _ C0 _ _ Ry6)(Y0a root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6
(ResF YGo y6 prev' RrY6 Ft SXt SLt YfXV(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend & _).
pose proof(YaVx low LowH root start y6 _ YGo _ base oev ocont prev' parent C0 Qr Ry6 Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6 ResL E17)as Lw6.
rewrite Tail in E17.
pose proof(Yp5 _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
pose proof(YN _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(Yvk _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
exists prev',parent;split;[|split;[|split;[exact Gap'|]]].
- refine(YIF _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn[globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
- intros a La;etransitivity;[exact(Lw6 a La)|].
rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1,(Lw4 a La),Mem3,(Lw1 a La),Mw;reflexivity.
Qed.
End QER.

Module QES.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs LowCells.
Import Parameters.
Import alignment.
Local Opaque Ys7 Ywd YGo YbGK strip_decs ld Y07 YUy.
Import Qmh QlF QjC Qj5 QAF.


Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(YfMj _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:Yaoz Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)base oev ocont rec ev x:
(forall a,low a ->w2n a<scratchStart) ->YaRb low root start ->
code start=Yi ->YoO root=true ->decls_good Yn9 root=true ->Yuq Yn9 start ->
YJK start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->
Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->YVU p=true ->excludes_site YB3 neutral p=true ->check_live false p=true ->YpF p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YdS(w2n rec)(globals w) ->Y4h p w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->
exists rec' ev',Yvz t base oev ocont rec' ev' /\YdS(w2n rec')(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->Yuq Yn9 w)
by(intros p w P;exact(proj1(YasM Yn9 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YJK w).
{ intros p w P;destruct Es as(y & Gy & Sy);pose proof(Ya7L root start p w _ _ P Gy)as Hg;destruct Hg as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YaJR st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YaJR st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,Yvz u11 base oev ocont pr pa /\YdS(w2n pr)(globals u11) /\low_kept low u11 s).
{ destruct Final as(pr & pa & Pl & Rest);exists pr,pa;rewrite Gend.
split;[exact(YIF _ _ _ _ _ _ _ Mend Gend Pl)|].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq Ys7(Seq Y07(Seq YUy(Seq Ywd
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq Ys7(Seq Y07(Seq YUy(Seq Ywd
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yvz w base oev ocont rec0 ev0)by exact(YIF s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:YdS(w2n rec0)(globals w))by exact Order.
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->YJj rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YJj,YaLb;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start Ys7 w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr Ys7 w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',Yvz u11 base oev ocont rec' ev' /\YdS(w2n rec')(globals u11) /\low_kept low u11 w).
{ pose proof(YIP _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' & Er & A1)|(y1 & A1 & E12)].
- injection Er as <-.
pose proof(YagG Ys7 w w u11 Ys7 _ base oev ocont rec0 ev0 Cw(Y0a root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF Ys7 w rec0 RrPre Fp SXp SLp YbGI(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & _).
pose proof(YaVx low LowH root start w u11 Ys7 _ base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw.
exists rec0,ev0;split;[exact P1|split;[exact(YXc Ys7 w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)|exact Lw]].
- pose proof(YagG Ys7 w w y1 Ys7 None base oev ocont rec0 ev0 Cw(Y0a root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF Ys7 w rec0 RrPre Fp SXp SLp YbGI(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & Keep1).
pose proof(YaVx low LowH root start w y1 Ys7 None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
pose proof(YXc Ys7 w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key Ys7=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(YeV key(Ys7,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(YIP _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' & Er & A2)|(y2 & A2 & E13)].
{ exfalso;injection Er as <-.
assert(Cy1:code y1=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yjh(Y07,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(YIP _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' & Er & A3)|(y3 & A3 & E14)].
{ exfalso;injection Er as <-.
assert(Cy2:code y2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yjh(YUy,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(YdFM y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' & m48' & m56' & P3 & Gap' & _ & _ & _ & _ & _ & _).
pose proof(YajQ _ _ _ _ A2)as Hy2;destruct Hy2 as(e2 & _ & Y2).
pose proof(YajQ _ _ _ _ A3)as Hy3;destruct Hy3 as(e3 & _ & Y3).
assert(O3:YdS(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(YsU ev0 Rd);lia|].
destruct O1 as(fp & sp & Fo1 & So1 & Oo);exists fp,sp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq Ywd(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start Ywd y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr Ywd y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=Yi)by exact(YN _ _ C0 _ _ Ry3).
pose proof(YIP _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' & Er & A4)|(y4 & A4 & E15)].
+ injection Er as <-.
pose proof(YagG Ywd y3 y3 u11 Ywd _ base oev ocont prev' parent Cy3(Y0a root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF Ywd y3 prev' RrPost Fq SXq SLq Ydvc(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4 & _).
pose proof(YaVx low LowH root start y3 u11 Ywd _ base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
exists prev',parent;split;[exact P4|split;[exact(YXc Ywd y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)|]].
intros a La;rewrite(Lw4 a La),Y3,Y2;exact(Lw1 a La).
+ exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YGo))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(Yjh(_,y4)(YN _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' & ev' & Pf & Of & Lf).
exists rec',ev';split;[refine(YIF u11 _ _ _ _ _ _ _ _ Pf);reflexivity|split;[exact Of|]].
intros a La;exact(eq_trans(Lf a La)(f_equal(fun m=>m a)Mw)).
Qed.
End QES.

Module QdlU.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh LowCells QiP Qaw Qmc QbA Qj4 QbP.
Import Parameters.
Import alignment.
Import QiX.
Import Qmh QB6 QCh.
Theorem marked_start_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:Yaoz Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)msg kind ret base oev ocont rec0 ev0 m48 m56:
(forall a,low a ->w2n a<scratchStart) ->YaRb low root start ->
(forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp) ->
code start=Yi ->YoO root=true ->decls_good Yn9 root=true ->Yuq Yn9 start ->
YJK start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->
mapped s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->kind<>n2w 0 ->Ybd s ->
YiE s Yfw ->Ya s(strlit "child_mark")m48 ->Ya s(strlit "child_mem_mark")m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->
Yvz s base oev ocont rec0 ev0 ->YdS(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->YVU p=true ->excludes_site YB3 neutral p=true ->check_live false p=true ->YpF p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YdS(w2n rec)(globals w) ->Y4h p w) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->
w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),w2n child+280<=w2n rec0 /\Yvz t base oev ocont rec child /\YdS(w2n rec)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL Arena C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & Fa & Da & Xa & La).
destruct frame_start_fragment as(Fs & Ds & Xs & Xmp).
assert(GlR:forall p w,reached root start p w ->Yuq Yn9 w)
by(intros p w P;exact(proj1(YasM Yn9 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YJK w).
{ intros p w P;destruct Es as(x & Gx & Sx);destruct(Ya7L root start p w _ _ P Gx)as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & endst & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(s0:=st)in Body end.
destruct(Ydl YfX _ s0 endst ret
(fun a b x Bad=>Yih YfX eq_refl a b _ Bad)Body)as(u & Prefix & Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::Yfw) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn[Yfw List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with |-context[FLOOKUP(locals u)?key]=>rewrite(Ybl key YfX eq_refl _ _ _ Prefix Logic.I)end;
unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:Ya u(strlit "cm")msg /\Ya u(strlit "kind")kind).
{ split;unfold Ya;rewrite Keep_u by(cbn;auto);assumption. }
destruct(YK6 _ _ _ _ _ _ _ Guard)as(G & Skip).
assert(Rs0:reached root start(Seq YfX(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(Yh guestFn_start_child)s(Seq YfX(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start YfX s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq YfX(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr YfX s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Skip.
destruct(Yp5 _ _ _ _ _ _ Skip)as(args & pc & ls & sh & value & opened & A & L & Call & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call)as Normal.
assert(Ru:exists q,reached root start(Seq q Ymh)u /\reached(Yh guestFn_start_child)s(Seq q Ymh)u /\Rr(Seq q Ymh)u /\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _(YaQC g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _(YaQC g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _(YaQC g q _ _ _ eq_refl Guard))end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo & Ru & RuL & RuR & Nq).
assert(Rentry:reached root start Ymh(set_locals(locals u)opened))
by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr Ymh(set_locals(locals u)opened))
by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn[eval extra.OPT_MMAP]in A;rewrite(proj1 U),(proj2 U)in A;injection A as <-.
assert(Mu:mapped u)by exact(YP _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),YavO in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st)in Call end.
 
assert(P0:Yvz s0 base oev ocont rec0 ev0)by exact(YIF s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:YdS(w2n rec0)(globals s0))by(unfold s0;cbn[set_locals globals];exact Order).
assert(C1:code s0=Yi)by(unfold s0;cbn[set_locals code];exact C).
destruct(YagG YfX s0 s0 u YfX None base oev ocont rec0 ev0 C1(Y0a root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0
(ResF YfX s0 rec0 RrP Fp Xp Lp Ybix(proj1(proj2 P0))O0)Prefix)as(Pu & _).
pose proof(YXc YfX s0 u(w2n rec0)None C1 Xp Lp Ybix O0 Prefix I)as Su.
pose proof(YaVx low LowH root start s0 u YfX None base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL Prefix)as Lpre.
 
assert(Om0:YdS(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn[set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(YXc YfX s0 u(w2n msg)None C1 Xp Lp Ybix Om0 Prefix I)as(fp & sp & Fpu & Spu & Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))
by exact(Yao(strlit "frame_mem_ptr")Ydv8 fp_closed(YfX,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn[set_var set_locals globals]in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(Yj u msg 120)as[len]eqn:Len;destruct(Yj u msg 40)as[gas]eqn:Gas;destruct(Yj u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' & sp' & Fg & Sg & O');rewrite Fpu in Fg;injection Fg as <-;rewrite Spu in Sg;injection Sg as <-.
assert(K:Ya frame(strlit "kind")kind /\Ya frame(strlit "msg")msg)by(split;unfold Ya;change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) || change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU & _).
pose proof(YFz frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:Ybd frame).
{ destruct Ew as(w & Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(Yao(strlit "evm_empty")Ydtk empty_closed(YfX,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(Ygnz frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(YIF u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)
Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)
as(child & rec & -> & Gap & Below & Record & Evt & Rt & N0 & N8 & N16 & Tail & B0 & B8).
destruct(Arena _ _ Ru)as(hp & fpa & spa & Ap & Oa).
assert(Ap':YaL frame hp fpa spa)by exact Ap.
pose proof(YTy frame opened ev0 kind msg hp fpa spa _(conj(proj1 Mu)(proj2 Mu))Ewu Ap' Oa
ltac:(destruct Ap as(_ & Fa9 & Sa9);rewrite Fpu in Fa9;injection Fa9 as <-;rewrite Spu in Sa9;injection Sa9 as <-;exact Place)Room
ltac:(unfold Y8;change(memory frame(msg+n2w 120)%w)with(Yj u msg 120);rewrite Len;exact Fit)
(proj1 Pu)(ex_intro _ rec0(proj1(proj2 Pu)))(proj1 K)(proj2 K)Call)as Hopen.
destruct Hopen as(_ & Lopen & _).
destruct(YamZ frame opened _(proj1 Mu)Call)as(_ & (rec' & Rc & So)).
rewrite Rt in Rc;injection Rc as <-.
 
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=Yi).
{ change(code opened=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(YP _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:YiE entry(strlit "csnap"::Yfw)).
{ intros k[<-|In].
- pose proof(YaKV(strlit "csnap")YfX eq_refl s0 u None Prefix Logic.I)as Shape.
unfold YH3,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w & W);exists w;unfold Ya;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)
as(entry2 & final & out & At2r & Me2 & Ge2 & F48 & F56 & F0 & Upper & Body2 & End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,YJj rec0 ev0 a \/w2n rec0<=w2n a ->~Qmh.YHY rec a).
{ intros a Where(off & Off & ->).
unfold YJj,YaLb in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(YaN6 opened base rec0 ev0(YaCn opened base rec0 ev0 Tail))as(Bt & _).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(YcXE opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(YaCn opened base rec0 ev0 Tail)as Fc.
rewrite(Ydi3 opened base rec0 ev0 k Fc ltac:(lia));destruct(Ydww opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(YaN6 opened base rec0 ev0 Fc);lia. }
assert(P2:Yvz entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+ rewrite F0 by auto;exact N0.
+ rewrite F0 by auto;exact N8.
+ rewrite F0 by auto;exact N16.
+ exact Nz.
+ apply F48;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+ apply F56;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+ exact L1.
+ exact L2.
+ exact L3.
+ lia.
+ exact Tail2.
- split;unfold Yj;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF & LvF).
destruct(YagG(Yh guestFn_frame_start)entry2 entry2 final(Yh guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(Y0a root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2
(ResF _ entry2 rec At2r Fs XsF LvF Yf0B ltac:(rewrite Ge2;exact Rt)ltac:(rewrite Ge2;exact So))Body2)as(Pf & _).
pose proof(YaVx low LowH root start entry2 final(Yh guestFn_frame_start)_ base oev ocont rec child C0 Qr At2 Fs Ds Xs
(GlR _ _ At2)(EsR _ _ At2)P2 ResL Body2)as Lstart.
assert(RecLow:scratchStart<=w2n rec).
{ pose proof(YFR frame opened _(conj(proj1 Mu)(proj2 Mu))(ex_intro _ hp(ex_intro _ fpa(ex_intro _ spa(conj Ap' Oa))))Call I)as Ga.
destruct Ga as(h2 & f2 & s2 & (H2 & F2 & S2) & O2).
destruct So as(f3 & s3 & F3 & S3 & O3);rewrite F2 in F3;injection F3 as <-.
unfold YbK in O2;lia. }
pose proof(YXc Ymh entry endst(w2n rec)_ Ce Xa La YfoM So Rest I)as Send.
injection End2 as Mend Gend.
assert(Lall:low_kept low endst s).
{ intros a Lw;pose proof(LowH a Lw)as Ha.
rewrite Mend,(Lstart a Lw),Upper.
- change(memory opened a=memory s a);rewrite(Lopen a Ha);exact(Lpre a Lw).
- intros(off & Off & Ea);subst a;rewrite(cell_offset rec child off Record Below ltac:(lia))in Ha;lia. }
exists child,rec;split;[lia|split;[|split;[exact Send|exact Lall]]].
exact(YIF endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl
(YIF final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End QdlU.

Module QdlV.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP LowCells.
Import Parameters.
Import alignment.
Import Qmh QlF QjC Qj5.


Theorem marked_start_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:Yaoz Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)x base oev ocont rec0 ev0:
(forall a,low a ->w2n a<scratchStart) ->YaRb low root start ->
code start=Yi ->YoO root=true ->decls_good Yn9 root=true ->Yuq Yn9 start ->
YJK start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->mapped s ->
Yvz s base oev ocont rec0 ev0 ->YdS(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->YVU p=true ->excludes_site YB3 neutral p=true ->check_live false p=true ->YpF p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YdS(w2n rec)(globals w) ->Y4h p w) ->
evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->
Yvz t base oev ocont rec0 ev0 /\YdS(w2n rec0)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & _).
destruct frame_start_fragment as(_ & _ & _ & Xmp).
assert(GlR:forall p w,reached root start p w ->Yuq Yn9 w)
by(intros p w P;exact(proj1(YasM Yn9 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YJK w).
{ intros p w P;destruct Es as(y & Gy & Sy);destruct(Ya7L root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s |+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq YfX(Seq(If Ycag(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq Ya89 Ymh))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start YfX s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq YfX(Seq(If Ycag(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq Ya89 Ymh))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr YfX s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:Yvz s0 base oev ocont rec0 ev0)by exact(YIF s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=Yi)by exact C.
assert(Inv:forall u r,evaluate(YfX,s0)=(r,u) ->Y5D r ->
Yvz u base oev ocont rec0 ev0 /\YdS(w2n rec0)(globals u) /\low_kept low u s).
{ intros u1 r A Hr;split;[exact(proj1(YagG YfX s0 s0 u1 YfX r base oev ocont rec0 ev0 C1(Y0a root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF YfX s0 rec0 RrP Fp Xp Lp Ybix(proj1(proj2 P0))Order)A))|].
split;[exact(YXc YfX s0 u1(w2n rec0)r C1 Xp Lp Ybix Order A Hr)|].
exact(YaVx low LowH root start s0 u1 YfX r base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL A). }
assert(Fin:Yvz u base oev ocont rec0 ev0 /\YdS(w2n rec0)(globals u) /\low_kept low u s).
{ destruct(YIP _ _ _ _ _ B)as[(r' & Er & A)|(u1 & A & B2)].
- injection Er as <-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1 & O1 & Lw1).
destruct(YIP _ _ _ _ _ B2)as[(r' & _ & G)|(u2 & G & B3)].
+ destruct(Ycoe _ _ _ _ _ _ G)as(Mg & Gg).
split;[exact(YIF u1 u _ _ _ _ _ Mg Gg P1)|split;[unfold YdS in *;rewrite Gg;exact O1|intros a La';rewrite Mg;exact(Lw1 a La')]].
+ exfalso;destruct(Ycoe _ _ _ _ _ _ G)as(Mg & Gg).
assert(Cu2:code u2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(YIP _ _ _ _ _ B3)as[(r' & _ & Sk)|(u3 & Sk & B4)].
* rewrite evaluate_eqn in Sk;discriminate Sk.
* rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(YIP _ _ _ _ _ B4)as[(r' & Eq & Op)|(u4 & Op & Af)].
-- injection Eq as <-.
exact(Yjh(Ya89,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(YcHc u4 u x Cu4 Af). }
destruct Fin as(Pu & Ou & Lu);split;[refine(YIF u _ _ _ _ _ _ _ _ Pu);reflexivity|split;[exact Ou|exact Lu]].
Qed.
End QdlV.

Module QEt.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao QkK LowCells QdlU QdlV Qaw QbU QGY QvP QkI Qcw QpI QF2 QGQ QHn.
Import list.
Import alist.
Import Parameters.
Import alignment.
 
Import Qrf Qmh Qiq QpI QF2 Qax.
Section DispLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis ResLA:YbjQ W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YJ p g args ->
entry_call s g args q ls rt ->forall a,low a ->YeI q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YJ p(strlit "child_message")args ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.
Definition dinv:=YGq(F:=F)base oev ocont.
Lemma YdHo p(s:state 64 F)f args pc ls rt o u:reached root start p s ->YJ p f args ->
YPv f args=true ->entry_call s f args pc ls rt ->dinv s ->
YaRb low pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->low_kept low u s.
Proof.
intros At Here Ok Entry(rec & ev & P & O)ResLC Run.
pose proof(YN _ _ C0 _ _ At)as Cs.
unfold YPv in Ok;apply Bool.andb_true_iff in Ok as(Xc & Lc).
assert(N:neutral f=true)by(cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
destruct neutral_frame_globals as(Gev & Gcc).
pose proof(YQa root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:YVU pc=true).
{ unfold YVU;rewrite(Yzm(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);
exact(Yzm(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs & _ & L & _).
pose proof(proj2(YaNJ Yn9 guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(Yeh mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
exact(YaVx low LowH pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR root start C0 Dr Gs _ _ Rb)(EsR root start Es _ _ Rb)
(YIF s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResLC Run).
Qed.
Lemma Yeuu p(s:state 64 F):reached_av W root start p s ->code s=Yi ->
excludes_site(w_call cm_w)Ybpi p=true ->YaRb low p s.
Proof.
intros Ap C Xb.
apply(YiIW W low p s(YkK4 W low root start _ _ ResLA Ap)).
intros body e'(p' & s' & g & args' & ls' & rt' & Ap' & Wg & Here' & Entry' & ->)a La.
assert(Ncm:cm_w g=false).
{ pose proof(YaT _ _ cm_table _ _ p' s' C Xb(Y2I _ _ _ _ _ Ap'))as Off.
destruct p';cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];cbn[w_call]in Off;exact Off. }
exact(LSum p' s' g args' body ls' rt'(YbT7 W root start _ _ p' s' Ap Ap')Wg Ncm Here' Entry' a La).
Qed.
Lemma YefO p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->code s=Yi ->YJ p f args ->
entry_call s f args pc ls rt ->Ybpi f=true ->W f=false ->YaRb low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry Al Wf.
assert(Edge:child_run p s pc(set_locals ls(dec_clock s))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(Yeuu _ _(YbCw W root start _ _ _ _ _ _ Aa Edge Here Wf)C(Yeh _ _ cm_table _ _ _ _ _ _ C Entry Al)).
Qed.
Lemma YlIS p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->W f=true ->cm_w f=false ->YJ p f args ->
entry_call s f args pc ls rt ->YaRb low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa Wf Ncm Here Entry.
assert(S:forall a,low a ->YeI pc(set_locals ls(dec_clock s))a)by(intros a La;exact(LSum p s f args pc ls rt Aa Wf Ncm Here Entry a La)).
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(S a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(S a La)_ _ _ _ R D).
Qed.
Lemma Yfzz p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->code s=Yi ->YJ p f args ->
entry_call s f args pc ls rt ->neutral f=true ->cm_w f=false ->YaRb low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry N Ncm;destruct(W f)eqn:Wf;[exact(YlIS p s f args pc ls rt Aa Wf Ncm Here Entry)|].
exact(YefO p s f args pc ls rt Aa C Here Entry(YjLQ f N Ncm)Wf).
Qed.

Lemma Yh40(st:state 64 F)args q ls rt c fv:code st=Yi ->entry_call st(strlit "child_message")args q ls rt ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->
w2n fv<=w2n c ->scratchStart<=w2n fv ->YaRb low q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Lo.
assert(Sum:forall a,low a ->YeI q(set_locals ls(dec_clock st))a).
{ intros a La;apply(YfC7 st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|left]]].
pose proof(LowH8 a La);lia. }
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(Sum a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(Sum a La)_ _ _ _ R D).
Qed.
Lemma YdlJ p(st:state 64 F)f l pc ls rt o u:reached root start p st ->reached_av W root start p st ->YJ p f l ->entry_call st f l pc ls rt ->
(Y5p f=true \/YPv f l=true) ->cm_w f=false ->dinv st ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->dinv u.
Proof.
intros At Aa Here Entry Which Ncm I Run Out;pose proof(YN _ _ C0 _ _ At)as Cs.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(Y5z base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(YeoZ st f l pc ls rt Cs Entry Dp)as Kb.
pose proof(YQa root start st p f l pc ls rt At Here Entry)as Lift.
assert(Aav:reached_av W root start pc(set_locals ls(dec_clock st))).
{ apply(av_child _ _ _ _ _ _ _ Aa);[destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]|exact(YeLl W _ _ _ _ _ _ Here(Wd f Dp))]. }
refine(Ydsm root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(pc,_)Off(Lift _ _(reached_root _ _))Aav Kb Ie Logic.I o u Run _).
destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YPv in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:Y4h pc(set_locals ls(dec_clock st))).
{ destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(YfhA W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold YPv in Nc;apply Bool.andb_true_iff in Nc as(Xc & Lc).
exact(YefP W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdMf f l)Cc O). }
exact(Ycs0 root start base oev ocont C0 Dr Gs Es p st f l pc ls rt o u At Here Nc Entry I ResC Run Out).
Qed.
Lemma Ycr6(s u t:state 64 F):low_kept low t u ->low_kept low u s ->low_kept low t s.
Proof. intros A B a La;rewrite(A a La);exact(B a La). Qed.
Ltac lsame:=intros ? ?;reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v & D)|(v & D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Ltac dcall_pre E Cn A L Ck Entry:=
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as <- _;noc Cn];
destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as <- _;noc Cn];
destruct(clock _=?0)eqn:Ck;[injection E as <- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
 
Lemma Yhaq(st:state 64 F)args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->
reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->
dinv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->low_kept low u st.
Proof.
intros At Aa La I(rec0 & c & v & m & Lf)E Out.
pose proof(YN _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as <- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(Yday st args b ls rt Cs Entry)as(-> & a & k' & c' & d & x & f & g & h & A' & Cm & Kd & M48 & M56 & Sc).
destruct(Yggn args La)as(k & a4 & a5 & a6 & a7 & Nz & ->).
destruct(YgpZ _ _ _ _ _ _ _ _ _ _ _ A')as(E0 & E1 & E2 & E3);cbn[eval]in E0,E1,E2,E3.
destruct Lf as(Hc & Hv & Hm & Cc0 & Sp & Fp & L1 & L1' & L2).
unfold Ya in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as <-;injection E1 as <-;injection E2 as <-;injection E3 as <-.
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & _);rewrite Cc0 in Cc;injection Cc as <-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))
as(Me & Ew & L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(YQa root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(YaNJ Yn9 guest_sizes_good st _ vs _ ls rt Cs L)as(Gse & Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR root start Es _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w /\reached_av W root start q w).
assert(ClS:Yaoz RrS fs_ok)by(apply Ydiw;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(Yh guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(YbCw W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->YVU q=true ->excludes_site YB3 neutral q=true ->check_live false q=true ->YpF q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->YdS(w2n rc)(globals w) ->Y4h q w)
by(intros zq zw zr ZH;exact(YcQW W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(YefO _ st _ _ _ ls rt Aa Cs(conj eq_refl eq_refl)Entry(proj2 neutral_cm)Wsc)as ResLC.
assert(ArenaC:forall q w,reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))(Seq q Ymh)w ->
exists hp fp sp,YaL w hp fp sp /\YbK hp fp sp)by(intros q w Rw;exact(Arena q w(Yn _ _ _ _ _ _ Rb Rw))).
destruct(evaluate(Yh guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;noc2 Out|];injection E as <- <-.
destruct(marked_start_child_low_R RrS ClS low(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v LowH ResLC ArenaC Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3
(YIF st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child & recn & _ & _ & _ & Lw).
exact Lw.
- injection E as <- <-;destruct Out as[D|[D|[(w & D)|(w & D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_low_R RrS ClS low(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev LowH ResLC Cs Qs Ds Gse Ese SubS R0S Me
(YIF st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(_ & _ & Lw).
exact Lw.
Qed.
Theorem Yivl(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->dinv(snd x) ->phase_ok ph(snd x) ->
forall r t,evaluate x=(r,t) ->continues r ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(YN _ _ C0 _ _ At)as Cs.
assert(DR:forall ph' q u,reached root start q u ->reached_av W root start q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->dinv v)
by(intros ph' q u Rq Raq Kq Iu Pu rr v Ev Cv;exact(Ydsm root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(q,u)ph' Rq Raq Kq Iu Pu rr v Ev Cv)).
assert(Desc:forall ph' q u,child_run p st q u ->~YaG0 W p st q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->low_kept low v u).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(YLd _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
assert(Callee:forall f l pc ls rt o u,YJ p f l ->entry_call st f l pc ls rt ->
(Y5p f=true \/YPv f l=true) ->cm_w f=false ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->low_kept low u st).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(Y5z base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(YeoZ st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(YeLl W _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YPv in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
exact(YdHo p st f l pc ls rt o u At Here Nc Entry I(Yfzz p st f l pc ls rt Aa Cs Here Entry N Ncm)Run). }
destruct ph.
- destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[disp_ok]in K;try discriminate K.
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;lsame.
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
exact(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply YaCB;intros ? ? H;exact H)K ltac:(refine(Y5z base oev ocont st _ _ _ I);reflexivity)Logic.I _ _ B Cn).
+ destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as <- <-;[lsame|noc Cn].
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as <- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as <- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _ <-|injection E as <- _;noc Cn].
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(YaN6 st base rec ev(YaCn st base rec ev Chain))as(B & R).
destruct(YsU ev R)as(_ & Lo).
intros a La;cbn[memory set_memory];refine(YBi a _ _ _ _ _ _ Sm).
destruct(YaHu ea eb)eqn:G.
* assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(Ycsj st ea eb rec ev dst val a(GlR root start C0 Dr Gs _ _ At)(EsR root start Es _ _ At)G Ev R B D Vv(or_introl Bl)).
* apply Bool.negb_true_iff in K.
exact(proj1 ResLA ea eb st dst val Aa G K D Vv a La).
+ apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
* injection E as <- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YaCB;intros ? ? H;exact H)K1 I Logic.I _ _ L Cn).
* pose proof(DR Off _ _(reached_child _ _ _ _ _ _ At(seq_left_run p1 p2 st))(av_child _ _ _ _ _ _ _ Aa(seq_left_run p1 p2 st)ltac:(apply YaCB;intros ? ? H;exact H))K1 I Logic.I _ _ L(or_introl eq_refl))as Iu.
exact(Ycr6 _ _ _(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply YaCB;intros ? ? H;exact H)K2 Iu Logic.I _ _ E Cn)(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YaCB;intros ? ? H;exact H)K1 I Logic.I _ _ L(or_introl eq_refl))).
+ apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply YaCB;intros ? ? H;exact H)K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply YaCB;intros ? ? H;exact H)K2 I Logic.I _ _ E Cn)].
+ destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K & Kh);apply Bool.andb_true_iff in K as(K & Which);apply Bool.andb_true_iff in K as(K & Ncm);apply Bool.andb_true_iff in K as(Dl & _);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:Y5p f=true \/YPv f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
* destruct(negb _)eqn:Sh in E;[injection E as <- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Lu.
destruct d as[[[]xx]|];cbn[YdsW]in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[exact Lu|noc Cn].
-- injection E as <- <-;exact Lu.
* destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++ apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;noc Cn].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Lu.
pose proof(YdlJ _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(Ycr6 _ _ _(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply YgrG)Khb ltac:(refine(Y5z base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ E Cn)Lu).
++ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & _);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+ dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
* apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Sh1 & Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(YdlJ _ st _[]b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yctu st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu & Sp).
destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct O as(fp & sp & Fg & Sg & _ & Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold Ya;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(Ycr6 _ _ _(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(refine(Y5z base oev ocont u _ _ _ Iu);reflexivity)Ph1 _ _ Tail Cn)Lu).
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))).
* apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(Which & Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:Y5p f=true \/YPv f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(YdlJ _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
exact(Ycr6 _ _ _(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(refine(Y5z base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ Tail Cn)Lu).
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as <- _;noc Cn);destruct(_ && _)%bool;injection E as _ <-;lsame.
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as _ <-;lsame.
- destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(YdlJ _ st _[]b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yctu st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu & Fp).
destruct Ph as(rec & c & Hc & Cc & Sp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & _);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1 & _).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold Ya in *;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(Ycr6 _ _ _(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(refine(Y5z base oev ocont u _ _ _ Iu);reflexivity)Ph2 _ _ Tail Cn)Lu).
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))).
- destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(YfC6 st l b ls rt Cs Entry)as Hb.
assert(RCM:Y4h b(set_locals ls(dec_clock st)) /\YaRb low b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
pose proof I as(rec'' & ev'' & P'' & fp'' & sp'' & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
destruct(ArenaCM _ st l Aa(conj eq_refl eq_refl))as(hp & fp & sp & (_ & Fa & _) & Oa).
rewrite Fp in Fa;injection Fa as <-;unfold YbK in Oa.
split;[exact(YfEM st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le)|exact(Yh40 st l b ls rt c fv Cs Entry Sp Fp Ord ltac:(lia))]. }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(YdHo _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb)as Lu.
pose proof(Ycs0 root start base oev ocont C0 Dr Gs Es _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj1 RCM)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
subst b.
destruct(YOX(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m & -> & Lv & Lm & Gu).
destruct launch_keys as(K1 & K2 & K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold Yawt,Ya in *;cbn[set_var set_locals locals globals];rewrite Gu;cbn[set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|
split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(Ycr6 _ _ _(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YbuZ)Kq ltac:(refine(Y5z base oev ocont u _ _ _ Iu);reflexivity)Ph3 _ _ Tail Cn)Lu).
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(YdHo _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb).
- destruct p;cbn[disp_ok]in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;
destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs & La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply YaCB;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+ injection E as <- <-;exact(Yhaq st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+ pose proof(Yhaq st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Lu.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u1 e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as <- <-;[exact Lu|noc Cn].
Qed.
End DispLow.
End QEt.

Module QEx.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 Qmc QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw.
Import Parameters.
Import alignment.
Import QpI QF2.
Import Qrf Qmh Qiq QER QES Qax.
Section LoopLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis ResLA:YbjQ W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YJ p g args ->
entry_call s g args q ls rt ->forall a,low a ->YeI q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YJ p(strlit "child_message")args ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.
Local Opaque Y8X YaDR rf_fin.
Lemma Ykbh(y u:state 64 F)rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->Yvz y base oev ocont rec ev ->
YdS(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->low_kept low u y.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_ & _ & _ & _ & Fh & Dh & Xh & _ & _ & _ & _ & _ & Sh0 & Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y |+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YaRm "err2"))))(strlit "finish_child")[])y0)
by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(YN _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn[evaluate_body extra.OPT_MMAP]in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists[];auto).
assert(Eb:b=Yh guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,YfX7 in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(YQa root start y0 _ _[]_ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(YaNJ Yn9 guest_sizes_good y0 _[]_ ls rt Cy0 L)as(Gf & Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w /\reached_av W root start q w).
assert(ClF:Yaoz RrF fs_ok)by(apply Ydiw;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(YbCw W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->YVU q=true ->excludes_site YB3 neutral q=true ->check_live false q=true ->YpF q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->YdS(w2n rc)(globals w) ->Y4h q w)
by(intros zq zw zr ZH;exact(YcQW W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(YefO root start low W ResLA LSum _ y0 _[]_ ls rt R0a Cy0(conj eq_refl eq_refl)Entry ltac:(vm_compute;reflexivity)Wfc)as ResLF.
assert(Pe:Yvz(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(YIF y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:YdS(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(Yh guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as <-.
pose proof(marked_finish_child_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev & parent & Pz & Oz & _ & Lz).
intros a La;exact(Lz a La).
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_ && _)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' & ev' & Pz & Oz & Lz).
assert(Rh:reached root start(YaRm "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))
by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
pose proof(YN _ _ C0 _ _ Rh)as Ch.
assert(Xch:excludes_site(w_call cm_w)Ybpi(YaRm "err2")=true)by(vm_compute;reflexivity).
pose proof(Yeuu root start low W ResLA LSum _ _ Rha Ch Xch)as ResLH.
assert(Ih:YGq base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(YIF z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(YaVx low LowH(YaRm "err2")_ _ z(YaRm "err2")None base oev ocont rec' ev' Ch(Y0a root start _ _ C0 Qr Rh)(reached_root _ _)Fh Dh Xh
(GlR root start C0 Dr Gs _ _ Rh)(EsR root start Es _ _ Rh)(YIF z1(set_var(strlit "err2")exn(set_locals(locals y0)z1))_ _ _ _ _ eq_refl eq_refl Pz)ResLH B)as Lh2.
intros a La;exact(eq_trans(Lh2 a La)(Lz a La)).
Qed.
Lemma YkSu(s u:state 64 F):reached root start Y8X s ->reached_av W root start Y8X s ->YGq base oev ocont s ->evaluate(Y8X,s)=(None,u) ->low_kept low u s.
Proof.
intros R Ra I E;destruct run_frames_shape as(_ & Hl & Hf).
destruct rf_checks as(Kd & Ne & Nh & Kgo & Fh & Dh & Xh & Fe & De & Xe & Se & Le & Sh0 & Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq YaDR rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s |+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq YaDR rf_fin)s1)
by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:YGq base oev ocont s1)by(refine(Y5z base oev ocont s _ _ _ I);reflexivity).
pose proof(YIP _ _ _ _ _ B)as H;destruct H as[(r' & Er & _)|(y1 & A1 & B2)];[discriminate Er|].
assert(Rd:reached root start YaDR s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(Ydsm root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(YaDR,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(Yivl root start base oev ocont low LowH C0 Dr Gs Es LowH8 W Wn Wd Wfs Wsc Tab ResA MSum ResLA LSum ArenaCM Arena Sites(YaDR,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Ly1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:low_kept low u1 y1).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YIP _ _ _ _ _ B2)as H;destruct H as[(r' & Er & Sk)|(y1' & Sk & B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
assert(Rb2:reached root start(Seq Yax7(If Ya8O YaZu rf_pop))y1)
by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq Yax7(If Ya8O YaZu rf_pop))y1)
by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(YIP _ _ _ _ _ B3)as H;destruct H as[(r' & Er & _)|(y2 & A2 & B4)];[discriminate Er|].
assert(Re:reached root start Yax7 y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(YN _ _ C0 _ _ Re)as Ce.
assert(Xce:excludes_site(w_call cm_w)Ybpi Yax7=true)by(vm_compute;reflexivity).
pose proof(Yeuu root start low W ResLA LSum _ _ Rea Ce Xce)as ResLE.
destruct Iy1 as(rec1 & ev1 & P1 & O1).
pose proof(YaVx low LowH Yax7 y1 y1 y2 Yax7 None base oev ocont rec1 ev1 Ce(Y0a root start _ _ C0 Qr Re)(reached_root _ _)Fe De Xe
(GlR root start C0 Dr Gs _ _ Re)(EsR root start Es _ _ Re)P1 ResLE A2)as Ly2.
pose proof(Yeut root start base oev ocont C0 Qr Dr Gs Es W Wn Tab ResA MSum _ _ _ None Re Rea Xce Fe De Xe Se Le(Yefx _ _ None None eq_refl(fun _ _=>eq_refl))(ex_intro _ rec1(ex_intro _ ev1(conj P1 O1)))A2 Logic.I)as Iy2.
assert(Rx:reached root start(If Ya8O YaZu rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec & ev & P2 & O2).
pose proof P2 as(Ev2 & Cc2 & Ch2 & B0 & _).
rewrite evaluate_eqn in B4;cbn[evaluate_body]in B4.
destruct(eval y2 Ya8O)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ YaZu rf_pop _ _ G2)as Step2.
unfold Ya8O in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k & z0 & Lk & Z0 & Wv).
cbn[eval]in Z0;injection Z0 as <-.
destruct(YWb _ _ _ _(YcRX y2 _ _(n2w 16)Cc2)Lk)as(k' & Ek & Kc);injection Ek as <-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+  
unfold YaZu in B4.
pose proof(YIP _ _ _ _ _ B4)as H;destruct H as[(r' & Er & _)|(z1 & X1 & B5)];[discriminate Er|].
pose proof(YIP _ _ _ _ _ B5)as H;destruct H as[(r' & Er & _)|(z2 & X2 & X3)];[discriminate Er|].
destruct(YajQ _ _ _ _ X1)as(v1 & _ & ->);destruct(YajQ _ _ _ _ X2)as(v2 & _ & ->).
rewrite evaluate_eqn in X3;cbn[evaluate_body eval]in X3;destruct(is_valid_value _ _ _ _);[injection X3 as <-|discriminate X3].
intros a La;exact(Ly2 a La).
+ pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(YeuZ y2 base base ev(YaCn y2 base base ev Ch2))as K16.
unfold Yj in K16;rewrite Kc in K16;injection K16 as ->.
cbn[word_cmp]in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
intros a La;rewrite(Ykbh y2 u1 rec ev Rp Rpa P2 O2 NB B4 a La);exact(Ly2 a La).
- rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;injection B2 as <-;intros a La;reflexivity. }
intros a La;change(memory u1 a=memory s a);rewrite(Fin a La);exact(Ly1 a La).
Qed.
Theorem YkSw(x:prog 64*state 64 F):fst x=While YaZv Y8X ->reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->
YGq base oev ocont(snd x) ->(exists w,FLOOKUP(locals(snd x))go_key=Some(ValWord w) /\ w<>n2w 0) ->
forall t,evaluate x=(None,t) ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros -> R Ra I(w & Gw & Nz)t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YaZv at 1 in E;cbn[eval]in E;unfold go_key in Gw;rewrite Gw in E;cbn in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;contradiction).
rewrite Bw in E;cbn[negb]in E.
assert(G:eval st YaZv=Some(ValWord(n2w 1))).
{ unfold YaZv;cbn[eval];rewrite Gw;cbn;rewrite Bw;reflexivity. }
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
destruct(evaluate(Y8X,dec_clock st))as[o u]eqn:B.
assert(N1:n2w 1<>(n2w 0:word 64))by(intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
assert(Rb:reached root start Y8X(dec_clock st))by(eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G N1 C)]).
pose proof(av_child W _ _ _ _ _ _ Ra(while_body_run _ _ _ _ G N1 C))as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YjMI(Y8X,dec_clock st)rf_loop_no_bc o u B)as(NB & NC).
destruct o as[res|].
- destruct res;try contradiction;discriminate E.
- assert(Iu0:YGq base oev ocont(dec_clock st))by(refine(Y5z base oev ocont st _ _ _ I);reflexivity).
pose proof(YkSu _ u Rb Rba Iu0 B)as Lu.
destruct(YkSt root start base oev ocont C0 Ms Qr Dr Gs Es W Wn Wd Wfs Wsc Wl Tab ResA MSum Sites _ u Rb Rba Iu0 B)as[(Iu & Gu)|(Ev & Cc & Gu)].
+ assert(Gu':FLOOKUP(locals u)go_key=Some(ValWord w))by(rewrite Gu;exact Gw).
pose proof(av_child W _ _ _ _ _ _ Ra(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))as Rna;specialize(Rna ltac:(wstep Wl)).
pose proof(IH(While YaZv Y8X,u)(YLd _ _ _ _(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))eq_refl
(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))Rna Iu(ex_intro _ w(conj Gu' Nz))t E)as Lt.
intros a La;rewrite(Lt a La);exact(Lu a La).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YaZv at 1 in E;cbn[eval]in E;unfold go_key in Gu;rewrite Gu in E;cbn in E.
injection E as <-;exact Lu.
Qed.
End LoopLow.
End QEx.

Module QDY.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
 
Definition Ybv2:=match Yh guestFn_process_message with
Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ c))))=>c | _=>panLang.Skip end.
Definition YdMl:=match Yh guestFn_process_message with Seq g _=>g | _=>panLang.Skip end.
Definition YcvM:=match Ybv2 with Seq _(Seq d _)=>d | _=>panLang.Skip end.
Definition Yc1R:=match Ybv2 with Seq _(Seq _(Seq _ r))=>r | _=>panLang.Skip end.
Definition pm_try:=match YcvM with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ t)))_=>t | _=>panLang.Skip end.
Definition YbL8:=match pm_try with panLang.Call(Some(_,Some(_,(_,h))))_ _=>h | _=>panLang.Skip end.
Definition YeRK:=match YbL8 with Seq(If _ a _)_=>a | _=>panLang.Skip end.
Definition YdMm:=match YbL8 with Seq _ b=>b | _=>panLang.Skip end.
Definition ldl(k:string)(o:N):exp 64:=panLang.Load One(increment(strlit k)(n2w o)).
Definition pcall(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(None,None))(strlit f)args.
Example pm_shape:
Yh guestFn_process_message=Seq YdMl(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Ybv2)))) /\
Ybv2=Seq panLang.Skip(Seq YcvM(Seq panLang.Skip Yc1R)) /\
YcvM=If(panLang.Cmp Equal(ldl "msg" 128)(panLang.Const(n2w 0)))(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]
(Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))panLang.Skip /\
pm_try=panLang.Call(Some(None,Some(evm_tag,(strlit "perr",YbL8))))(strlit "depth0_prepare")[] /\
YbL8=Seq(If(panLang.Cmp Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)))YeRK panLang.Skip)YdMm /\
YdMm=Seq(pcall "state_restore"[Var Local(strlit "prep_snapshot")])(Seq(panLang.Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 200)])(panLang.Const(n2w 0)))(Seq(pcall "refill_frame_state_gas" [])
(Seq(pcall "frame_halt"[Var Local(strlit "perr")])(Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))
(Seq(Assign Global(strlit "cur_cont")(Var Local(strlit "parent_cont")))(panLang.Return(Var Local(strlit "child"))))))))) /\
Yc1R=DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq(panLang.Store(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 24)])(Var Local(strlit "snapshot")))
(Seq(pcall "frame_start" [])(Seq(pcall "run_frames" [])(panLang.Return(Var Local(strlit "child")))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_checks:
YPv(strlit "state_snapshot")[]=true /\YPv(strlit "depth0_prepare")[]=true /\
YPv(strlit "state_restore")[Var Local(strlit "prep_snapshot")]=true /\YPv(strlit "refill_frame_state_gas")[]=true /\
YPv(strlit "frame_halt")[Var Local(strlit "perr")]=true /\YPv(strlit "frame_start")[]=true /\
no_return YdMl=true /\no_return YeRK=true /\no_return(While YaZv Y8X)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_guard_shape:YdMl=If(panLang.Cmp Lower(panLang.Const(n2w 1024))(ldl "msg" 128))(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma YhG0 {F}(s:state 64 F)b r ev:framed_chain s b r ev ->r=b ->marked_chain s b r ev.
Proof.
intros Ch;pose proof(YeuZ s b r ev Ch)as K0.
destruct Ch as[ev' B R K|r e pa pr kd B R P V K Nz Gap Tl];intros Eq;[exact(marked_base s b ev' B R K)|].
exfalso;subst r;rewrite K0 in K;injection K as <-;apply Nz;reflexivity.
Qed.
Lemma YhGZ {F}(s:state 64 F)b ev:framed_chain s b b ev ->marked_chain s b b ev.
Proof. intros Ch;exact(YhG0 s b b ev Ch eq_refl). Qed.
Fixpoint ends_out(p:prog 64):bool:=match p with Seq _ b=>ends_out b | panLang.Return _|Raise _ _=>true | _=>false end.
Lemma YfTI {F} p(s t:state 64 F):ends_out p=true ->evaluate(p,s)<>(None,t).
Proof.
revert s t;induction p;intros s0 t0 K E;cbn[ends_out]in K;try discriminate K.
- destruct(YIP _ _ _ _ _ E)as[(r' & D & _)|(u & _ & E2)];[discriminate D|exact(IHp2 _ _ K E2)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Example pm_ends:ends_out YeRK=true /\ends_out YdMm=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx Qax.
Section PM.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis ResLA:YbjQ W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YJ p g args ->
entry_call s g args q ls rt ->forall a,low a ->YeI q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YJ p(strlit "child_message")args ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.
Lemma YdMk base oev ocont p(y:state 64 F)f args pc ls rt o u:reached_av W root start p y ->YJ p f args ->
YPv f args=true ->cm_w f=false ->entry_call y f args pc ls rt ->YGq base oev ocont y ->
evaluate(pc,set_locals ls(dec_clock y))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YGq base oev ocont u /\low_kept low u y.
Proof.
intros Ra Here Ok Ncm Entry I Run Out.
pose proof(Y2I _ _ _ _ _ Ra)as R;pose proof(YN _ _ C0 _ _ R)as C.
assert(N:neutral f=true)by(unfold YPv in Ok;apply Bool.andb_true_iff in Ok as(Xc & _);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:Y4h pc(set_locals ls(dec_clock y))).
{ pose proof I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(YfhA W root start C0 Wn MSum p y f args pc ls rt rec Ra Wf Here Entry Cc O).
- pose proof Ok as Ok';unfold YPv in Ok';apply Bool.andb_true_iff in Ok' as(Xc & Lc).
exact(YefP W root start p(plain_call f args)y f args pc ls rt rec C0 Wn Tab ResA MSum Ra Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdMf f args)Cc O). }
split.
- exact(Ycs0 root start base oev ocont C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I ResC Run Out).
- exact(YdHo root start base oev ocont low LowH C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I(Yfzz root start low W ResLA LSum p y f args pc ls rt Ra C Here Entry N Ncm)Run).
Qed.
Lemma Yfzd(y z:state 64 F)f args vs pc ls sh v:extra.OPT_MMAP(eval y)args=Some vs ->lookup_code(code y)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
evaluate(panLang.Call(Some(None,None))f args,y)=(None,set_locals(locals y)z) ->
clock y<>0 /\shape_of v=sh.
Proof.
intros A L B N;rewrite evaluate_eqn in N;cbn[evaluate_body]in N;rewrite A,L in N.
destruct(clock y=?0)eqn:Ck;[discriminate N|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate,B in N.
destruct(negb _)eqn:Sh in N;[discriminate N|];apply Bool.negb_false_iff,bool_decide_spec in Sh;exact(conj Ck Sh).
Qed.
Lemma step_call base oev ocont(y t:state 64 F)f args rest v:reached_av W root start(Seq(panLang.Call(Some(None,None))f args)rest)y ->
YPv f args=true ->cm_w f=false ->YGq base oev ocont y ->evaluate(Seq(panLang.Call(Some(None,None))f args)rest,y)=(Some(panSem.Return v),t) ->
exists y',YGq base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R Ok Ncm I E.
pose proof E as E'.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ E' A L Cb)as N.
destruct(Yfzd y u f args vs pc ls sh value A L Cb N)as(Ck & Sh).
assert(Entry:entry_call y f args pc ls sh)by(exists vs;repeat split;assumption).
assert(Rc:reached_av W root start(panLang.Call(Some(None,None))f args)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(YdMk base oev ocont _ y f args pc ls sh _ u Rc(conj eq_refl eq_refl)Ok Ncm Entry I Cb(or_introl(ex_intro _ value(conj eq_refl Sh))))as(Iu & Lu).
exists(set_locals(locals y)u);split;[refine(Y5z base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ N)|wstep Wl]|exact Rest]].
Qed.
Lemma YfaD base oev ocont(y t:state 64 F)e val rest v:reached_av W root start(Seq(panLang.Store e val)rest)y ->
mark_store(panLang.Store e val)=false ->YGq base oev ocont y ->evaluate(Seq(panLang.Store e val)rest,y)=(Some(panSem.Return v),t) ->
exists y',YGq base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R K I E.
destruct(YIP _ _ _ _ _ E)as[(r' & Er & S)|(y' & S & Rest)].
{ exfalso;injection Er as <-;rewrite evaluate_eqn in S;cbn[evaluate_body]in S.
repeat match type of S with context[match ?x with _=>_ end]=>destruct x in S end;discriminate S. }
assert(Rs:reached_av W root start(panLang.Store e val)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(Yhdf _ _ _ _ S)as(dst & w & m & D & Vv & Sm & ->).
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(YaN6 y _ rec ev(YaCn y _ rec ev Chain))as(B & Rr).
destruct(YsU ev Rr)as(_ & Lo).
assert(Miss:forall a,(YJj rec ev a \/low a) ->misses_words a dst(flatten w)).
{ intros a Where;destruct(YaHu e val)eqn:G.
- destruct Where as[Cell|La].
+ exact(Ycsj y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(Y2I _ _ _ _ _ Rs))(EsR root start Es _ _(Y2I _ _ _ _ _ Rs))G Ev Rr B D Vv(YeIz rec ev a B Cell)).
+ assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(Ycsj y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(Y2I _ _ _ _ _ Rs))(EsR root start Es _ _(Y2I _ _ _ _ _ Rs))G Ev Rr B D Vv(or_introl Bl)).
- destruct Where as[Cell|La].
+ exact(proj1 ResA e val y dst w rec ev Rs G K Ev Cc Rr B D Vv a Cell).
+ exact(proj1 ResLA e val y dst w Rs G K D Vv a La). }
exists(set_memory m y);split;[exists rec,ev;split;[|exact O]|split;[|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ S)|wstep Wl]|exact Rest]]].
- apply(Ycsk y _ _ oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn[memory set_memory];exact(YBi a _ _ _ _ _(Miss a(or_introl Cell))Sm).
- intros a La;cbn[memory set_memory];exact(YBi a _ _ _ _ _(Miss a(or_intror La))Sm).
Qed.
Lemma YhEx(y t:state 64 F)k1 e1 k2 e2 e3 r:evaluate(Seq(Assign Global k1 e1)(Seq(Assign Global k2 e2)(panLang.Return e3)),y)=(r,t) ->
memory t=memory y.
Proof.
intros E;destruct(YIP _ _ _ _ _ E)as[(r' & -> & A)|(y1 & A & E2)].
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;repeat match type of A with context[match ?x with _=>_ end]=>destruct x in A end;injection A as _ <-;reflexivity.
- destruct(YajQ _ _ _ _ A)as(v1 & _ & ->).
destruct(YIP _ _ _ _ _ E2)as[(r' & -> & A2)|(y2 & A2 & E3)].
+ rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2;repeat match type of A2 with context[match ?x with _=>_ end]=>destruct x in A2 end;injection A2 as _ <-;reflexivity.
+ destruct(YajQ _ _ _ _ A2)as(v2 & _ & ->).
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;repeat match type of E3 with context[match ?x with _=>_ end]=>destruct x in E3 end;injection E3 as _ <-;reflexivity.
Qed.
Lemma YhaX base oev ocont(y t:state 64 F)x f args q r:reached_av W root start(DecCall x One f args q)y ->
YPv f args=true ->cm_w f=false ->YGq base oev ocont y ->evaluate(DecCall x One f args q,y)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->
exists y' z,YGq base oev ocont y' /\low_kept low y' y /\reached_av W root start q y' /\evaluate(q,y')=(r,z) /\memory t=memory z /\globals t=globals z.
Proof.
intros R Ok Ncm I E Rr.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val| |]|];try(injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[o z]eqn:Tail;injection E as <- <-.
destruct(YdMk base oev ocont _ y f args b ls rt _ u R(conj eq_refl eq_refl)Ok Ncm Entry I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as(Iu & Lu).
exists(set_var x val(set_locals(locals y)u)),z;split;[refine(Y5z base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)|apply YbuZ]|]].
split;[exact Tail|split;reflexivity].
Qed.
Lemma YkWZ:FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rest_low base oev ocont(y t:state 64 F)v:reached_av W root start Yc1R y ->YGq base oev ocont y ->
evaluate(Yc1R,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & _ & _ & Hr);destruct pm_checks as(Ns & _ & _ & _ & _ & Nfs & _ & _ & Nw).
rewrite Hr in E,R.
destruct(YhaX base oev ocont y t _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity)I E(or_intror(ex_intro _ v eq_refl)))as(y1 & z & I1 & L1 & R1 & E1 & Mt & _).
destruct(YfaD base oev ocont y1 z _ _ _ v R1 eq_refl I1 E1)as(y2 & I2 & L2 & R2 & E2).
destruct(step_call base oev ocont y2 z _ _ _ v R2 Nfs ltac:(vm_compute;reflexivity)I2 E2)as(y3 & I3 & L3 & R3 & E3).
pose proof E3 as E3'.
destruct(Yp5 _ _ _ _ _ _ E3)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ E3' A L Cb)as N.
destruct(Yfzd y3 u _ _ vs pc ls sh value A L Cb N)as(Ck & _).
cbn[extra.OPT_MMAP]in A;injection A as <-.
assert(Entry:entry_call y3(strlit "run_frames")[]pc ls sh)by(exists[];repeat split;assumption).
assert(Rc:reached_av W root start(pcall "run_frames"[])y3)by(eapply(av_child W);[exact R3|apply seq_left_run|wstep Wl]).
pose proof(YN _ _ C0 _ _(Y2I _ _ _ _ _ R3))as Cy3.
assert(Pc:pc=Yh guestFn_run_frames).
{ unfold lookup_code in L;rewrite Cy3,YkWZ in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
pose proof(YQa root start y3 _ _[]_ ls sh(Y2I _ _ _ _ _ Rc)(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(av_child W _ _ _ _ _ _ Rc(called_run _ _ _ _ _ _ _ Entry))as Rba;specialize(Rba ltac:(wstep Wl)).
destruct run_frames_shape as(Hb & _ & _).
rewrite Hb in Cb,Rb,Rba.
destruct(YbxZ _ _ _ _ _ _ _ Cb)as(g & e1 & G & Sg & B1 & ->).
cbn[eval]in G;injection G as <-.
assert(Re1:reached_av W root start(Seq(While YaZv Y8X)(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Rba|exact(dec_run(strlit "go")One(panLang.Const(n2w 1))_(set_locals ls(dec_clock y3))(ValWord(n2w 1))eq_refl Sg)|wstep Wl]).
destruct(YIP _ _ _ _ _ B1)as[(r' & Er & Wr)|(wend & Wr & Ret)].
{ exfalso;injection Er as <-;exact(no_return_sound(While YaZv Y8X,_)Nw _ _ Wr value eq_refl). }
assert(Rw:reached_av W root start(While YaZv Y8X)(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Re1|apply seq_left_run|wstep Wl]).
destruct I3 as(rec & ev & P3 & O3).
assert(Ie:YGq base oev ocont(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(exists rec,ev;split;[refine(YIF y3 _ _ _ _ _ _ _ _ P3);reflexivity|exact O3]).
assert(Go:exists w,FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))go_key=Some(ValWord w) /\w<>n2w 0).
{ exists(n2w 1);split;[unfold go_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity]|].
intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. }
pose proof(YkSw root start base oev ocont low LowH C0 Ms Qr Dr Gs Es LowH8 W Wn Wd Wfs Wsc Wl Tab ResA MSum ResLA LSum ArenaCM Arena(SitesAll base oev ocont)
(While YaZv Y8X,_)eq_refl(Y2I _ _ _ _ _ Rw)Rw Ie Go wend Wr)as Lw.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
rewrite evaluate_eqn in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;[|discriminate Rest];
destruct(_<=?_)in Rest;[injection Rest as _ <-|discriminate Rest].
intros a La;rewrite Mt;cbn[memory empty_locals set_locals].
rewrite(Lw a La);cbn[memory set_var set_locals dec_clock set_clock].
transitivity(memory y3 a);[reflexivity|];rewrite(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma if_skip_none(g:exp 64)p(y u:state 64 F):ends_out p=true ->evaluate(If g p panLang.Skip,y)=(None,u) ->u=y.
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(YfTI p y u K E)|rewrite evaluate_eqn in E;injection E as <-;reflexivity].
Qed.
Lemma Yi7I(g:exp 64)p(y u:state 64 F)v:no_return p=true ->evaluate(If g p panLang.Skip,y)<>(Some(panSem.Return v),u).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(no_return_sound(p,y)K _ _ E v eq_refl)|rewrite evaluate_eqn in E;discriminate E].
Qed.
Lemma YiZS base oev ocont(y t:state 64 F)v:reached_av W root start YbL8 y ->YGq base oev ocont y ->
evaluate(YbL8,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & Hh & Ht & _);destruct pm_checks as(_ & _ & Nr & Nrf & Nfh & _ & _ & Np & _).
destruct pm_ends as(Ep & _).
rewrite Hh in E,R.
destruct(YIP _ _ _ _ _ E)as[(r' & Er & A)|(y0 & A & E2)].
{ exfalso;injection Er as <-;exact(Yi7I _ _ _ _ _ Np A). }
pose proof(if_skip_none _ _ _ _ Ep A)as ->.
assert(Rt:reached_av W root start YdMm y)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ A)|wstep Wl]).
rewrite Ht in E2,Rt.
destruct(step_call base oev ocont y t _ _ _ v Rt Nr ltac:(vm_compute;reflexivity)I E2)as(y1 & I1 & L1 & R1 & E3).
destruct(YfaD base oev ocont y1 t _ _ _ v R1 eq_refl I1 E3)as(y2 & I2 & L2 & R2 & E4).
destruct(YfaD base oev ocont y2 t _ _ _ v R2 eq_refl I2 E4)as(y3 & I3 & L3 & R3 & E5).
destruct(step_call base oev ocont y3 t _ _ _ v R3 Nrf ltac:(vm_compute;reflexivity)I3 E5)as(y4 & I4 & L4 & R4 & E6).
destruct(step_call base oev ocont y4 t _ _ _ v R4 Nfh ltac:(vm_compute;reflexivity)I4 E6)as(y5 & I5 & L5 & R5 & E7).
pose proof(YhEx _ _ _ _ _ _ _ _ E7)as Mt.
intros a La;rewrite Mt,(L5 a La),(L4 a La),(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma Ybp8(x:varname)sh e p(s t:state 64 F)r:evaluate(Dec x sh e p,s)=(r,t) ->r<>Some Error ->
exists val u,eval s e=Some val /\sh=shape_of val /\evaluate(p,set_var x val s)=(r,u) /\t=set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[val|];[|intros E;injection E as <- _;intros D;contradiction].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|intros E;injection E as <- _;intros D;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;intros[= <- <-]_;exists val,u;auto.
Qed.
Definition dlow base oev ocont(r:option(result 64))(u y:state 64 F):=
(r=None ->YGq base oev ocont u /\low_kept low u y) /\(forall v,r=Some(panSem.Return v) ->low_kept low u y).
Lemma YbqM base oev ocont r(u y:state 64 F):r<>None ->(forall v,r<>Some(panSem.Return v)) ->dlow base oev ocont r u y.
Proof. intros A B;split;[intros D;contradiction|intros v D;exfalso;exact(B v D)]. Qed.
Lemma YlDw base oev ocont(y u:state 64 F)r:reached_av W root start pm_try y ->YGq base oev ocont y ->
evaluate(pm_try,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & Htry & Hh & _);destruct pm_checks as(_ & Nd & _);destruct pm_ends as(_ & Eh).
assert(Ehand:ends_out YbL8=true)by(rewrite Hh;exact Eh).
rewrite Htry in R,E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in Ck].
rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y(strlit "depth0_prepare")[]b ls rt)by(exists[];repeat split;assumption).
destruct(evaluate(b,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]|].
apply Bool.negb_false_iff,bool_decide_spec in Sh;injection E as <- <-.
destruct(YdMk base oev ocont _ y _[]b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as(Iz & Lz).
split;[intros _;split;[refine(Y5z base oev ocont z1 _ _ _ Iz);reflexivity|intros a La;exact(Lz a La)]|intros v D;discriminate D].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]].
destruct(FLOOKUP(eshapes y)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(YdMk base oev ocont _ y _[]b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_intror(ex_intro _ exn eq_refl)))as(Iz & Lz).
assert(Rh:reached_av W root start YbL8(set_var(strlit "perr")exn(set_locals(locals y)z1)))
by(eapply(av_child W);[exact R|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)|wstep Wl]).
assert(Ih:YGq base oev ocont(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(refine(Y5z base oev ocont z1 _ _ _ Iz);reflexivity).
split;[intros ->;exfalso;exact(YfTI _ _ _ Ehand E)|].
intros v ->;intros a La;rewrite(YiZS base oev ocont _ _ v Rh Ih E a La);exact(Lz a La).
Qed.
Lemma Ylxv base oev ocont(y u:state 64 F)r:
reached_av W root start(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))y ->
YGq base oev ocont y ->
evaluate(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)),y)=(r,u) ->
dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_checks as(Ns & _).
assert(Rok:r=None \/(exists v,r=Some(panSem.Return v)) \/((r<>None) /\forall v,r<>Some(panSem.Return v))).
{ destruct r as[[| | | |v| |]|];try(right;right;split;[discriminate 1|intros v' D;discriminate D]);[right;left;exists v;reflexivity|left;reflexivity]. }
destruct Rok as[Rn|[Rr|(Nn & Nr)]];[| |exact(YbqM _ _ _ r u y Nn Nr)].
all:assert(Rc:r=None \/exists v,r=Some(panSem.Return v))by(first[left;exact Rn|right;exact Rr]).
all:destruct(YhaX base oev ocont y u _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity)I E Rc)as(y1 & z & I1 & L1 & Rq & Eq & Mu & Gu).
all:assert(NE:r<>Some Error)by(destruct Rc as[->|(v & ->)];discriminate).
all:destruct(Ybp8 _ _ _ _ _ _ _ Eq NE)as(v1 & z1 & V1 & S1 & Eq1 & Ez).
all:destruct(Ybp8 _ _ _ _ _ _ _ Eq1 NE)as(v2 & z2 & V2 & S2 & Eq2 & Ez1).
all:assert(R2:reached_av W root start pm_try(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))
by(eapply(av_child W);[eapply(av_child W);[exact Rq|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
all:assert(I2:YGq base oev ocont(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(refine(Y5z base oev ocont y1 _ _ _ I1);reflexivity).
all:destruct(YlDw base oev ocont _ _ r R2 I2 Eq2)as(Fn & Fr).
all:split;[intros Dn;destruct(Fn Dn)as(Iz & Lz);split;[refine(Y5z base oev ocont z2 _ _ _ Iz);[rewrite Mu,Ez,Ez1;reflexivity|rewrite Gu,Ez,Ez1;reflexivity]|]
|intros v' Dv;pose proof(Fr v' Dv)as Lz].
all:intros a La;rewrite Mu,Ez,Ez1;cbn[memory set_locals];rewrite(Lz a La);exact(L1 a La).
Qed.
Lemma YfOv base oev ocont(y u:state 64 F)r:reached_av W root start YcvM y ->YGq base oev ocont y ->
evaluate(YcvM,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & Hd & _).
rewrite Hd in E,R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y _)as[[[w]| | ]|]eqn:G;try(injection E as <- _;apply YbqM;[discriminate|intros v D;discriminate D]).
lazymatch type of R with reached_av _ _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(av_child W _ _ _ _ _ _ R Step)as RS;specialize(RS ltac:(wstep Wl));exact(Ylxv base oev ocont y u r RS I E).
- rewrite evaluate_eqn in E;injection E as <- <-;split;[intros _;split;[exact I|intros a _;reflexivity]|intros v D;discriminate D].
Qed.

Import QiX.
Definition YeRJ(s:state 64 F):=mapped s /\exists msg hp fp sp len gas bank oev ocont,
Ya s(strlit "msg")msg /\YaL s hp fp sp /\YbK hp fp sp /\
FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) /\
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64 /\
Yj s msg 120=panSem.Word len /\Yj s msg 40=panSem.Word gas /\Yj s msg 48=panSem.Word bank /\Ybd s.
Theorem pm_low(s t:state 64 F)v:reached_av W root start(Yh guestFn_process_message)s ->YeRJ s ->
evaluate(Yh guestFn_process_message,s)=(Some(panSem.Return v),t) ->low_kept low t s.
Proof.
intros R(Map & msg & hp & fp & sp & len & gas & bank & oev & ocont & Hm & Ap & Oa & Ev & Cc & Place & Room & Len & Gas & Bank & Ew)E.
destruct pm_shape as(Hb & Ha & _);destruct pm_checks as(_ & _ & _ & _ & _ & _ & Ng & _).
rewrite Hb in E,R.
destruct(YIP _ _ _ _ _ E)as[(r' & Er & G)|(g1 & G & E1)].
{ exfalso;injection Er as <-;exact(no_return_sound(YdMl,s)Ng _ _ G v eq_refl). }
assert(Gg:=G);rewrite pm_guard_shape in G;pose proof(if_skip_none _(Raise evm_tag(panLang.Const(n2w 7)))_ _ eq_refl G)as ->.
assert(R1:reached_av W root start(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Ybv2))))s)
by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ Gg)|wstep Wl]).
destruct(YIP _ _ _ _ _ E1)as[(r' & Er & Sk)|(g2 & Sk & E2)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(R2:reached_av W root start(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Ybv2)))s)
by(eapply(av_child W);[exact R1|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
destruct(Ybp8 _ _ _ _ _ _ _ E2 ltac:(discriminate))as(v1 & u1 & V1 & S1 & E3 & ->).
destruct(Ybp8 _ _ _ _ _ _ _ E3 ltac:(discriminate))as(v2 & u2 & V2 & S2 & E4 & ->).
set(s3:=set_var(strlit "parent_cont")v2(set_var(strlit "parent")v1 s))in E4.
assert(R3:reached_av W root start(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Ybv2)s3)
by(eapply(av_child W);[eapply(av_child W);[exact R2|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
assert(Hm3:Ya s3(strlit "msg")msg)by(unfold s3;apply Yexl;[apply Yexl;[exact Hm|discriminate]|discriminate]).
assert(Aa:extra.OPT_MMAP(eval s3)[Var Local(strlit "msg");panLang.Const(n2w 0)]=Some[ValWord msg;ValWord(n2w 0)])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Hm3;rewrite Hm3;reflexivity).
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite Aa in E4.
pose proof(YN _ _ C0 _ _(Y2I _ _ _ _ _ R3))as C3.
destruct(lookup_code(code s3)(strlit "frame_open")[ValWord msg;ValWord(n2w 0)])as[[b[ls rt]]|]eqn:L;[|discriminate E4].
destruct(clock s3=?0)eqn:Ck;[discriminate E4|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E4.
assert(Entry:entry_call s3(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]b ls rt)
by(exists[ValWord msg;ValWord(n2w 0)];split;[exact Aa|split;assumption]).
unfold lookup_code in L;rewrite C3,YavO in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of E4 with context[evaluate(?pb,?st)]=>set(fe:=st)in E4;set(fb:=pb)in E4 end.
destruct(evaluate(fb,fe))as[o1 z1]eqn:Bo.
change(evaluate(Yh guestFn_frame_open,fe)=(o1,z1))in Bo.
destruct o1 as[[| | | |cv| |]|];try discriminate E4.
destruct(_ && _)%bool eqn:Shp in E4;[|discriminate E4];apply Bool.andb_true_iff in Shp as[Sa Sb];apply bool_decide_spec in Sa,Sb.
destruct(evaluate(Ybv2,_))as[o z]eqn:Ea;injection E4 as -> <-.
assert(Kf:Ya fe(strlit "kind")(n2w 0) /\Ya fe(strlit "msg")msg).
{ split;unfold Ya,fe;cbn[set_locals locals].
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 0)));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mf:mapped fe)by exact(path_mapped _ _ _ _ Ms(YQa root start s3 _ _ _ _ _ _(Y2I _ _ _ _ _ R3)(conj eq_refl eq_refl)Entry _ _(reached_root _ _))).
destruct Ap as(Hh & Hf & Hs).
pose proof(YFz fe z1 oev msg fp sp len _ Mf Ev(proj2 Kf)Hf Hs ltac:(unfold YbK in Oa;lia)Place Room Len Bo)as Fit.
destruct(YliV fe z1 oev ocont msg fp sp len gas bank _ Mf Ev Cc(proj1 Kf)(proj2 Kf)Hf Hs
ltac:(unfold YbK in Oa;lia)ltac:(unfold YbK in Oa;lia)ltac:(unfold YbK in Oa;lia)Place Room Len Fit Gas Bank Ew Bo)
as(child & rec & Ecv & _ & Pz).
pose proof(YTy fe z1 oev(n2w 0)msg hp fp sp _ Mf Ew(conj Hh(conj Hf Hs))Oa Place Room
ltac:(unfold Y8;change(memory fe(msg+n2w 120)%w)with(Yj s msg 120);rewrite Len;exact Fit)
Ev(ex_intro _ ocont Cc)(proj1 Kf)(proj2 Kf)Bo)as Hop.
destruct Hop as(_ & Lop & _).
destruct(YamZ fe z1 _(proj1 Mf)Bo)as(_ & (rec' & Rc & So)).
pose proof Pz as(Evz & Ccz & Chz & O0z & O8z).
rewrite Ccz in Rc;injection Rc as <-.
set(c0:=set_var(strlit "child")cv(set_locals(locals s3)z1))in Ea.
assert(I0:YGq rec oev ocont c0).
{ exists rec,child;split;[|exact So].
exact(YIF z1 c0 _ _ _ _ _ eq_refl eq_refl(conj Evz(conj Ccz(conj(YhGZ z1 rec child Chz)(conj O0z O8z))))). }
assert(L0:low_kept low c0 s).
{ intros a La;change(memory z1 a=memory s a);exact(Lop a(LowH a La)). }
assert(Rc0:reached_av W root start Ybv2 c0)by(eapply(av_child W);[exact R3|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bo Sa Sb)|wstep Wl]).
rewrite Ha in Ea,Rc0.
destruct(YIP _ _ _ _ _ Ea)as[(r' & Er & Sk)|(c1 & Sk & Ea1)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rd:reached_av W root start YcvM c0)
by(eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|apply seq_left_run|wstep Wl]).
assert(Lz:low_kept low z c0).
{ destruct(YIP _ _ _ _ _ Ea1)as[(r' & Er & D)|(d & D & Ea2)].
- injection Er as <-;exact(proj2(YfOv rec oev ocont c0 z _ Rd I0 D)v eq_refl).
- destruct(proj1(YfOv rec oev ocont c0 d None Rd I0 D)eq_refl)as(Id & Ld).
destruct(YIP _ _ _ _ _ Ea2)as[(r' & Er & Sk)|(d1 & Sk & Ea3)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rr:reached_av W root start Yc1R d)
by(eapply(av_child W);[eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|exact(seq_right_run _ _ _ _ D)|wstep Wl]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
intros a La;rewrite(rest_low rec oev ocont d z v Rr Id Ea3 a La);exact(Ld a La). }
intros a La;cbn[memory set_locals];rewrite(Lz a La);exact(L0 a La).
Qed.
End PM.
End QDY.

Module QE8.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks QDY QDg Qbt.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QkK Qax.
 
Lemma Yi8f g:in_wn g=true ->neutral g=true.
Proof.
unfold in_wn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold Yhm8 in I;cbn[List.map List.In]in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Lemma Yi8e g:Y5p g=true ->in_wn g=false.
Proof.
unfold Y5p;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold YfQq in I;cbn[List.map List.In]in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Example in_wn_facts:in_wn(strlit "frame_start")=false /\in_wn(strlit "start_child")=false /\
forallb(YaE(w_call in_wn)YlE)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Definition YeIF {F}(pc:prog 64)(e:state 64 F):=YaoP in_wn pc e /\YaIt in_wn pc e.
Definition low_w {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YbjQ in_wn(fun x=>x=a)pc e /\
(forall p s g args q ls rt,reached_av in_wn pc e p s ->in_wn g=true ->cm_w g=false ->YJ p g args ->
entry_call s g args q ls rt ->YeI q(set_locals ls(dec_clock s))a).
 
Definition YkhN {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
mapped e /\YJK e /\w2n a+8<=scratchStart /\
YeIF pc e /\low_w pc e a /\
(forall q u,reached pc e(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp) /\
(forall p s args,reached_av in_wn pc e p s ->YJ p(strlit "child_message")args ->exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp) /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v) /\
YeRJ e.
Lemma YkhG:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YkhI {F}(st u:state 64 F)args pc ls sh v(a:word 64):code st=Yi ->
entry_call st(strlit "process_message")args pc ls sh ->YkhN pc(set_locals ls(dec_clock st))a ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a.
Proof.
intros C Entry(Me & Ee & Low & (Res & MS) & (ResL & LS) & Arena & ArenaCM & Sites & Ready)Run.
destruct in_wn_facts as(Wfs & Wsc & Tab).
pose proof Entry as(vs & _ & L & _).
pose proof(YaNJ Yn9 guest_sizes_good st _ vs pc ls sh C L)as(Gl & Dg).
pose proof(checked_callee st _ args pc ls sh C Entry)as Qc.
assert(Pc:pc=Yh guestFn_process_message).
{ unfold lookup_code in L;rewrite C,YkhG in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
assert(LowH:forall x,x=a ->w2n x<scratchStart)by(intros x ->;lia).
assert(LowH8:forall x,x=a ->w2n x+8<=scratchStart)by(intros x ->;exact Low).
exact(pm_low _(set_locals ls(dec_clock st))(fun x=>x=a)LowH C Me Qc Dg Gl Ee LowH8 in_wn Yi8f Yi8e Wfs Wsc(fun g H=>H)Tab Res MS ResL
ltac:(intros ? ? ? ? ? ? ? A Wg Nc H En x ->;exact(LS _ _ _ _ _ _ _ A Wg Nc H En))ArenaCM Arena Sites _ u v(av_root _ _ _)Ready Run a eq_refl).
Qed.
 
End QE8.

Module QD1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Import QBH QbF QcE.
Import QJX QaY QpH.
Import QOW QanP Qanu Qae.
Import QajC QaL Qg0 QG QMi QbK Qaj Qg7 QfO.
Import SourceSemantics Parameters.
Import alignment.
Import QcQ Qac Qaf Qad Qrv Qau QaL.
Import ffi.
Import Qf0 QaZ Qdy QiH QtI Qi9 Qnc Qdb.
Import QEM QjZ QDg Qao.
Open Scope N_scope.
 
Fixpoint lex(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p|d::r=>match descend d p with Some q=>lex r q|None=>None end end.
Fixpoint mark_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then[[]]else[])++match p with
|Seq a b=>map(cons seq_first)(mark_paths mark a)++map(cons seq_second)(mark_paths mark b)
|If _ a b=>map(cons conditional_yes)(mark_paths mark a)++map(cons conditional_no)(mark_paths mark b)
|Dec _ _ _ a=>map(cons declaration_tail)(mark_paths mark a)
|DecCall _ _ _ _ a=>map(cons binding_tail)(mark_paths mark a)
|_=>[]end.
Lemma YeIu mark ds:forall p q,lex ds p=Some q ->mark q=true ->List.In ds(mark_paths mark p).
Proof.
induction ds as[|d r IH];intros p q L M.
- injection L as E;subst q;destruct p;cbn[mark_paths];rewrite M;left;reflexivity.
- cbn[lex]in L;destruct(descend d p)as[b|]eqn:D;[|discriminate L].
destruct d,p;cbn[descend]in D;try discriminate D;injection D as <-;cbn[mark_paths];apply in_or_app;right;
first[apply in_map;exact(IH _ _ L M)
|apply in_or_app;left;apply in_map;exact(IH _ _ L M)
|apply in_or_app;right;apply in_map;exact(IH _ _ L M)].
Qed.
Section Follow.
Context {F:Type}.
Lemma Yeud ds:forall p(s:state 64 F)q t,follows_route ds p s q t ->lex ds p=Some q.
Proof.
induction ds as[|d r IH];intros p s q t Fo;[destruct Fo as[-> _];reflexivity|].
destruct Fo as(b & u & D & _ & Rest);cbn[lex];rewrite D;exact(IH _ _ _ _ Rest).
Qed.
Lemma Ycng ds:forall p(s:state 64 F)q t d b u,follows_route ds p s q t ->descend d q=Some b ->child_run q t b u ->
follows_route(ds++[d])p s b u.
Proof.
induction ds as[|e r IH];intros p s q t d b u Fo D C.
- destruct Fo as[-> ->];exists b,u;split;[exact D|split;[exact C|split;reflexivity]].
- destruct Fo as(c & v & E & Cv & Rest);exists c,v;split;[exact E|split;[exact Cv|exact(IH _ _ _ _ _ _ _ Rest D C)]].
Qed.
Lemma Yfey root(s:state 64 F)p st:top_reached root s p st ->exists ds,follows_route ds root s p st.
Proof.
induction 1 as[|p q s0 _ IH|p q s0 u _ IH E|g p q s0 w _ IH E|x sh e p s0 val _ IH E Sh|key sh f args q s0 body ls rt val u _ IH En Run S1 S2].
- exists[];split;reflexivity.
- destruct IH as(ds & Fo);exists(ds++[seq_first]);exact(Ycng _ _ _ _ _ seq_first _ _ Fo eq_refl(seq_left_run _ _ _)).
- destruct IH as(ds & Fo);exists(ds++[seq_second]);exact(Ycng _ _ _ _ _ seq_second _ _ Fo eq_refl(seq_right_run _ _ _ _ E)).
- destruct IH as(ds & Fo);pose proof(branch_run g p q s0 w E)as Br.
destruct(negb(bool_decide(w=n2w 0)));[exists(ds++[conditional_yes]);exact(Ycng _ _ _ _ _ conditional_yes _ _ Fo eq_refl Br)|exists(ds++[conditional_no]);exact(Ycng _ _ _ _ _ conditional_no _ _ Fo eq_refl Br)].
- destruct IH as(ds & Fo);exists(ds++[declaration_tail]);exact(Ycng _ _ _ _ _ declaration_tail _ _ Fo eq_refl(dec_run _ _ _ _ _ _ E Sh)).
- destruct IH as(ds & Fo);exists(ds++[binding_tail]);exact(Ycng _ _ _ _ _ binding_tail _ _ Fo eq_refl(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma seq_child(a b c:prog 64)(s u:state 64 F):child_run(Seq a b)s c u ->(c=a /\u=s) \/(c=b /\evaluate(a,s)=(None,u)).
Proof. inversion 1;subst;auto. Qed.
Lemma YcTJ g(a b c:prog 64)(s u:state 64 F):child_run(If g a b)s c u ->
exists w,eval s g=Some(ValWord w) /\c=(if negb(bool_decide(w=n2w 0))then a else b) /\u=s.
Proof. inversion 1;subst;eauto. Qed.
End Follow.
Definition Ye5X(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_create_message")|_=>false end.
Example create_paths:mark_paths Ye5X Ybe=[Yfes].
Proof. vm_compute;reflexivity. Qed.
Example route_parts:create_branch<>YII /\If YKa create_branch YII<>Yku.
Proof. split;vm_compute;discriminate. Qed.
Theorem YlR7 {F}(en st:state 64 F)msg ptr p args:
code en=Yi ->Ya en(strlit "msg")msg ->Yra en msg ->
Yj en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached Ybe en p st ->YJ p(strlit "process_create_message")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(Yfey _ _ _ _ R)as(ds & Fo).
assert(Mk:Ye5X p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[Ye5X];apply bool_decide_spec;reflexivity. }
pose proof(YeIu _ _ _ _(Yeud _ _ _ _ _ Fo)Mk)as In.
rewrite create_paths in In;destruct In as[<-|[]].
change(follows_route(YqV++[seq_first;conditional_yes;binding_tail;seq_second])Yjo en p st)in Fo.
destruct(YQt _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(YPy en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 Ytt)in D1,C1;cbn[descend]in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as <-.
destruct(YcTJ _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal YX3(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb u _ 24 v V)as(m & Ptr & Read);unfold Ya in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End QD1.

Module QzB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi9 Qdb Qhj Qe7.
Import QtI.
Import Qsi Qdc Qah QD1 QDg Qao.
Open Scope N_scope.
 
Definition YhAx:=call_closure 5000[] [strlit "alloc"].
Definition YbH9 f:=existsb(fun g=>bool_decide(g=f))YhAx.
Definition Ybns key:=List.forallb(Qah.entry_ok key YbH9)(functions guestAst)=true.
Example alloc_keys:Ybns(strlit "evm_empty") /\Ybns(strlit "ev") /\Ybns(strlit "cur_cont") /\YbH9(strlit "alloc")=true.
Proof. unfold Ybns;vm_compute;repeat split;reflexivity. Qed.
Lemma YBn {F} key(Ok:Ybns key)(s t:state 64 F)q hp fp sp:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->follows_route YqV Yjo s q t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C P O H;rewrite YbOS in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold Ybu7 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(?pb,?sb)=(Some(panSem.Return _),_) |- _=>
pose proof(Yao key YbH9 Ok(pb,sb)C(Yzm key YbH9 Ok _ _ _ _ _ _ C Enter(proj2(proj2(proj2 alloc_keys))))_ _ Body)as KA;
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(YAB _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> & Room & New & Order & Mem)end.
change(w2n hp+96<=w2n(Yaa hp(n2w 96)))in Room.
unfold Ybnk in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(Ya6S,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YNX st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yaa hp(n2w 96)));lia)E)as(Loc & Glob & Clean)end.
unfold YbrO in Decl;inversion Decl;subst;cbn[set_var set_locals globals];rewrite Glob;exact KA.
Qed.
Definition YeTs(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_message")|_=>false end.
Example ordinary_paths:mark_paths YeTs Ybe=[Y0u].
Proof. vm_compute;reflexivity. Qed.
Lemma YkhH:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YkhB {F}(en st:state 64 F)m ptr hp fp sp p args pc ls sh:
code en=Yi ->Ya en(strlit "msg")m ->YaL en hp fp sp ->YbK hp fp sp ->w2n m+176<=w2n hp ->
Yj en m 24=panSem.Word ptr ->
top_reached Ybe en p st ->YJ p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->
let e:=set_locals ls(dec_clock st)in
pc=Yh guestFn_process_message /\Ya e(strlit "msg")m /\
YaL e(Yaa hp(n2w 96))fp sp /\YbK(Yaa hp(n2w 96))fp sp /\
(forall a,w2n a+8<=w2n hp ->memory e a=memory en a) /\
(forall key,Ybns key ->FLOOKUP(globals e)key=FLOOKUP(globals en)key).
Proof.
intros C Msg P O Fit Cell R Here Entry e.
pose proof(YN _ _ C _ _(YbAd R))as Cs.
destruct(Yfey _ _ _ _ R)as(ds & Fo).
assert(Mk:YeTs p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YeTs];apply bool_decide_spec;reflexivity. }
pose proof(YeIu _ _ _ _(Yeud _ _ _ _ _ Fo)Mk)as In.
rewrite ordinary_paths in In;destruct In as[<-|[]].
change(follows_route(YqV++[seq_first;conditional_no])Yjo en p st)in Fo.
destruct(YQt _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
assert(Region:Yra en m)by(exists hp,fp,sp;auto).
destruct(YPy en u b m ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct(YOo en u YdI hp fp sp C P O Pre)as(Pu & Ou & _ & Keep).
pose proof(fun key Ok=>YBn key Ok en u YdI hp fp sp C P O Pre)as Gk.
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & <- & <-).
rewrite(proj2 Ytt)in D1,C1;cbn[descend]in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exfalso;exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as <-.
destruct(YcTJ _ _ _ _ _ _ C2)as(w & _ & _ & ->).
cbn[YII YJ]in Here;destruct Here as[_ <-].
pose proof Entry as(vs & Args & L & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Mu;rewrite Mu in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cs,YkhH in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Pc Ls _;subst pc ls.
split;[reflexivity|split].
- unfold e,Ya;cbn[locals set_locals].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[exact Pu|split;[exact Ou|split]];[intros a Lo;exact(Keep a Lo)|intros key Ok;exact(Gk key Ok)].
Qed.
Import QDY Qpy QbF QY Qab.
Import Parameters.
 
Definition Yeq2 {F}(en:state 64 F)(m:word 64):=exists len gas bank oev ocont,
FLOOKUP(globals en)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ocont) /\Ybd en /\
Yj en m 120=panSem.Word len /\Yj en m 40=panSem.Word gas /\Yj en m 48=panSem.Word bank.
Theorem YgGS {F}(en st:state 64 F)m ptr p args pc ls sh:
mapped en ->Ya en(strlit "msg")m ->Yra en m ->Yj en m 24=panSem.Word ptr ->Yeq2 en m ->
top_reached Ybe en p st ->YJ p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->
pc=Yh guestFn_process_message /\YeRJ(set_locals ls(dec_clock st)) /\YJK(set_locals ls(dec_clock st)).
Proof.
intros M Msg(hp & fp & sp & P & O & Fit)Cell(len & gas & bank & oev & ocont & Ev & Cc & (w & Em) & Len & Gas & Bank)R Here Entry.
destruct(YkhB en st m ptr hp fp sp p args pc ls sh(proj1 M)Msg P O Fit Cell R Here Entry)as(Pc & Me & Pe & Oe & Keep & Gk).
destruct alloc_keys as(Ke & Kv & Kc & _).
pose proof(w2n_lt hp)as Hl.
assert(Field:forall k,k<=168 ->Yj(set_locals ls(dec_clock st))m k=Yj en m k).
{ intros k Kb;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
pose proof(path_mapped _ _ _ _ M(YbAd R))as Ms.
split;[exact Pc|split].
- split;[exact Ms|].
exists m,(Yaa hp(n2w 96)),fp,sp,len,gas,bank,oev,ocont.
split;[exact Me|split;[exact Pe|split;[|split;[rewrite(Gk _ Kv);exact Ev|split;[rewrite(Gk _ Kc);exact Cc|]]]]].
+ exact Oe.
+ pose proof Oe as(_ & _ & Sf & _);destruct O as(_ & Hs & _);split;[left;lia|split;[lia|]].
rewrite !Field by lia;split;[exact Len|split;[exact Gas|split;[exact Bank|]]].
exists w;rewrite(Gk _ Ke);exact Em.
- exists(ValWord w);split;[rewrite(Gk _ Ke);exact Em|reflexivity].
Qed.
End QzB.

Module QE3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa.
Import QcL Qgg Qax QbG QvJ QiH QDg Qao Qbt QQ Qab Qaw.
Import Parameters.
Open Scope N_scope.
 
Definition YbKM(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition YbLb(p:prog 64):bool:=match p with
|Seq q(Seq panLang.Skip(Seq panLang.Skip(DecCall k _ f[]_)))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&negb(YbKM(Seq q panLang.Skip))|_=>false end.
Example open_tables:forallb(YaE YbKM YlE)(functions guestAst)=true /\
forallb(YaE YbKM Yjl)(functions guestAst)=true /\excludes_site YbKM Yjl Yf2=true /\
forallb(YaE YbLb(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ygwk q:YbLb(Seq q Ymh)=negb(YbKM(Seq q Ymh)).
Proof.
unfold YbLb,Ymh,YbjY.
replace(bool_decide(strlit "snapshot"=strlit "snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
replace(bool_decide(strlit "state_snapshot"=strlit "state_snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
destruct q;reflexivity.
Qed.
Theorem YjLL {F}(start e:state 64 F)pc L:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start L ->YB QG.entry_call start L ->
reached QG.entry_call start pc e ->excludes_site YbLb(fun _=>true)pc=true ->
forall q u,reached pc e(Seq q Ymh)u ->L<=clock u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Proof.
intros M B U P Root X q u Path Low.
destruct open_tables as(T1 & T2 & T3 & T4).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce.
pose proof(YaT YbLb(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite Ygwk in Off;apply Bool.negb_false_iff in Off.
exact(YkX YbKM start u(Seq q Ymh)L T1 T2 eq_refl eq_refl T3
ltac:(intro tag;destruct tag;reflexivity)ltac:(intros tag tail;destruct tag;vm_compute;reflexivity)
M B U P Off(Yn _ _ _ _ _ _ Root Path)Low).
Qed.
Example process_open_excluded:excludes_site YbLb(fun _=>true)(Yh guestFn_process_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjRK {F}(e u:state 64 F)pc q:code e=Yi ->excludes_site YbLb(fun _=>true)pc=true ->
reached pc e(Seq q Ymh)u ->exists kind args,q=panLang.Call kind(strlit "frame_open")args.
Proof.
intros Ce X Path;destruct open_tables as(_ & _ & _ & T4).
pose proof(YaT YbLb(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite Ygwk in Off;apply Bool.negb_false_iff in Off.
destruct q;try discriminate Off;cbn[YbKM]in Off;apply bool_decide_spec in Off;subst;eauto.
Qed.
End QE3.

Module QzH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa.
Import QcL Qgg Qax QbG QvJ QiH QDg Qao Qbt QQ Qab Qaw.
Import Parameters.
Open Scope N_scope.
 
Definition YbEh(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example cm_call_tables:forallb(YaE YbEh YlE)(functions guestAst)=true /\
forallb(YaE YbEh Yjl)(functions guestAst)=true /\excludes_site YbEh Yjl Yf2=true /\
YbEh QG.entry_call=false /\YbEh(Seq Yf2 YpC)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YaM5 {F}(start e:state 64 F)pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start L ->YB QG.entry_call start L ->
reached QG.entry_call start pc e ->reached pc e p s ->YJ p(strlit "child_message")args ->L<=clock s ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct cm_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:YbEh p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YbEh];apply bool_decide_spec;reflexivity. }
exact(YkX YbEh start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity)ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(Yn _ _ _ _ _ _ Root Path)Low).
Qed.
End QzH.

Module QFt.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QfO.
Open Scope N_scope.
Local Opaque evaluate.
 
Local Ltac resume_entry H :=
destruct H as(vs & Args & Lookup & Nonzero);
rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma Yh0O {F} x p(s:state 64 F)q u:x=TimeOut \/x=Error ->
child_run p s q u ->fst(evaluate(q,u))=Some x ->fst(evaluate(p,s))=Some x.
Proof.
intros X Edge T;destruct X as[->| ->];(
destruct Edge;rewrite(evaluate_eqn _);cbn[evaluate_body];try rewrite fix_clock_evaluate;
[rewrite H,(proj2(bool_decide_spec _)H0);
change(set_var x val s)with(set_locals(locals s |+ (x,val))s)in T;
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));exact T
|destruct(evaluate(p,s))as[[res|]next];cbn[fst]in T|-*;[exact T|discriminate T]
|rewrite H;exact T
|rewrite H;cbn[ValWord];destruct(negb _);exact T
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn[fst]in T;[|discriminate T];
injection T as ->;destruct kind as[[[[k name]|]handler]|];reflexivity
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn[fst]in T;[|discriminate T];
injection T as ->;reflexivity
|rewrite H;cbn[ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn[negb];
destruct(evaluate(p,dec_clock s))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;reflexivity
|rewrite H;cbn[ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)eq_refl),H1;
rewrite(proj2(bool_decide_spec _)H2),H3;exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);
destruct(evaluate(q,_))eqn:E;cbn[fst]in T|-*;exact T]).
Qed.
Theorem YgLb {F} x root(start:state 64 F)p s:x=TimeOut \/x=Error ->
reached root start p s ->fst(evaluate(p,s))=Some x ->fst(evaluate(root,start))=Some x.
Proof. intros X;induction 1;intro T;[exact T|exact(IHreached(Yh0O _ _ _ _ _ X H0 T))]. Qed.
 
Theorem YkrZ {F} root(start t:state 64 F)v p s kind f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start(Seq(panLang.Call kind f args)p)s ->clock t<clock s.
Proof.
intros Run R.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(Seq(panLang.Call kind f args)p,s))<>Some x).
{ intros x X Tc;pose proof(YgLb _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn[fst]in Root;destruct X as[->| ->];discriminate Root. }
assert(Unf:forall w,evaluate(panLang.Call kind f args,s)=w ->fst(evaluate(Seq(panLang.Call kind f args)p,s))=
match w with(None,s1)=>fst(evaluate(p,s1))|(r,_)=>r end).
{ intros w Ew;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Ew;destruct w as[[r|]x];reflexivity. }
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
- exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite(Unf(Some TimeOut,empty_locals s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
- assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(YwH _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
Import Qao.
 
Theorem YgLm {F} root(start t:state 64 F)v p s f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start p s ->YJ p f args ->clock t<clock s.
Proof.
intros Run R Here.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(p,s))<>Some x).
{ intros x X Tc;pose proof(YgLb _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn[fst]in Root;destruct X as[->| ->];discriminate Root. }
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(YwH _ _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(YwH _ _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
End QFt.

Module QFu.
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
Import Qxf QvL Qxk QfT QcT Qzq QfI QgF QbR QiW Qlb Qah QCb QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qax Qan QZ Qbw QaU Qaj Qcu QcI Qdg Qct QaN QaL Qch Qba Qs1 Qbi Qqj Qss QbK Qa0 Qee Qff QbY QQ Qda Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs Qbc QBt Qbt Qd8 QfC QCG Qab Qai QpR Qjb Qaf QfO Qao Qde QJ Qfj QCl Qac Qag QlA QbG QBU Qfo Qfk QbB QhG Qaa QaG Qg0 Qvc QG Qt4 QBB QcG QbJ Qlh Qad QFz QDg QFE Qam QpY QbU Qse Qae Qw3 QBn QhV QCi QCV QFi.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp. Import QpI QF2 QzH QFt.
Open Scope N_scope. Local Opaque evaluate Yi. Import Qrm. Import QnN QaP. Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag. Import QJ Qaf QbU Qyg Quv. Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks QDY QDg Qbt.
Import QE8.
Import Parameters.
Import QD1 Qi9 QzB.
Import QE3 QiH.
Open Scope N_scope.
 
Definition YkhC {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
YeIF pc e /\low_w pc e a /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v).
Lemma Yfkp {F}(en st:state 64 F)p f args pc ls sh:
top_reached Ybe en p st ->YJ p f args ->QJ.entry_call st f args pc ls sh ->
reached Ybe en pc(set_locals ls(dec_clock st)).
Proof.
intros R Here Entry;eapply reached_child;[exact(YbAd R)|];destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)].
Qed.




 
End QFu.

Module QH2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa.
Import QcL Qgg Qax QbG QvJ QiH QDg Qao Qbt QQ Qab Qaw.
Import Parameters.
Open Scope N_scope.
 
Definition start_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "start_child")|_=>false end.
Example start_call_tables:forallb(YaE start_call YlE)(functions guestAst)=true /\
forallb(YaE start_call Yjl)(functions guestAst)=true /\excludes_site start_call Yjl Yf2=true /\
start_call QG.entry_call=false /\start_call(Seq Yf2 YpC)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yljf {F}(start e:state 64 F)pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start L ->YB QG.entry_call start L ->
reached QG.entry_call start pc e ->reached pc e p s ->YJ p(strlit "start_child")args ->L<=clock s ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct start_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:start_call p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[start_call];apply bool_decide_spec;reflexivity. }
exact(YkX start_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity)ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(Yn _ _ _ _ _ _ Root Path)Low).
Qed.
End QH2.

Module QFM.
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
Import Qxf QvL Qxk QfT QcT Qzq QfI QgF QbR QiW Qlb Qah QCb QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qax Qan QZ Qbw QaU Qaj Qcu QcI Qdg Qct QaN QaL Qch Qba Qs1 Qbi Qqj Qss QbK Qa0 Qee Qff QbY QQ Qda Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs Qbc QBt Qbt Qd8 QfC QCG Qab Qai QpR Qjb Qaf QfO Qao Qde QJ Qfj QCl Qac Qag QlA QbG QBU Qfo Qfk QbB QhG Qaa QaG Qg0 Qvc QG Qt4 QBB QcG QbJ Qlh Qad QFz QDg QFE Qam QpY QbU Qse Qae Qw3 QBn QhV QCi QCV QFi.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp. Import QpI QF2.
Open Scope N_scope. Local Opaque evaluate Yi. Import Qrm. Import QnN QaP. Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag. Import QJ Qaf QbU Qyg Quv. Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks QDY QDg Qbt.
Import QE8.
Import Parameters.
Import QD1 Qi9.

Import QFu QzB QE3 QFt QH2 Qah QiH.
Open Scope N_scope.
 
Definition Yeqs(f:funname):bool:=negb(bool_decide(f=strlit "evm_init")) && negb(bool_decide(f=strlit "main")).
Example empty_kept:List.forallb(Qah.entry_ok(strlit "evm_empty")Yeqs)(functions guestAst)=true /\
Qah.keeps_key(strlit "evm_empty")Yeqs(Yh guestFn_process_message)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YgGY {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YeIF pc e /\low_w pc e a.
Lemma YlSg {F}(start en ret:state 64 F)out lower mw ptr p st args pc ls sh cell:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ybe en ->lower<=clock ret ->
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->
Ya en(strlit "msg")mw ->Yra en mw ->Yj en mw 24=panSem.Word ptr ->
Yeq2 en mw ->top_reached Ybe en p st ->YJ p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->
YgGY pc(set_locals ls(dec_clock st))cell ->YkhC pc(set_locals ls(dec_clock st))cell.
Proof.
intros M B Prior Saved Enter Time Run Msg Region Cell Fields R Here Entry(Rm & Rl).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split;[exact Rm|split;[exact Rl|]].
intros base oev ocont p' s args' pc' ls' sh' rec ev Path Here' Entry' Placed Order c v m La.
destruct(YgGS en st mw ptr p args pc ls sh Me Msg Region Cell Fields R Here Entry)as(Pc & Ready & _).
destruct Ready as(Map & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew).
assert(Ce:code(set_locals ls(dec_clock st))=Yi)by exact(proj1 Map).
pose proof(Yn _ _ _ _ _ _(Yfkp en st p _ args pc ls sh R Here Entry)Path)as Rw.
split;[exact(path_mapped _ _ _ _ Map Path)|split].
- destruct Ew as(w & Gw);exists w.
destruct empty_kept as(Ek & Kp).
rewrite <-Pc in Kp.
pose proof(proj2(Yam(strlit "evm_empty")Yeqs Ek pc _ p' s Ce Kp Path))as G.
change(FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w));rewrite G;exact Gw.
- pose proof(YgLm _ _ _ _ _ _ _ _ Run Rw Here')as Strict.
destruct(Yljf start(set_locals ls(dec_clock st))pc(lower+1)p' s args' M B Prior Saved
(Yn _ _ _ _ _ _ Enter(Yfkp en st p _ args pc ls sh R Here Entry))Path Here' ltac:(lia))
as(hp & fp & sp & (_ & Fp & _) & Ord).
destruct La as(_ & _ & _ & _ & _ & Fv & _);rewrite Fp in Fv;injection Fv as ->.
unfold YbK in Ord;lia.
Qed.
End QFM.

Module QcqZ.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QCh QeV QGE QGM QCP Qao.
Import Parameters.
Import alignment.
Import LowCells QbU QapV Qagq Qax.
Import list.
Import alist.
Import QpI.
Open Scope N_scope.
 
Section Layer.
Context {F:Type}(W0 W:funname->bool).








End Layer.
End QcqZ.

Module Qcq0.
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
Import Qxf QvL Qxk QfT QcT Qzq QfI QgF QbR QiW Qlb Qah QCb QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qax Qan QZ Qbw QaU Qaj Qcu QcI Qdg Qct QaN QaL Qch Qba Qs1 Qbi Qqj Qss QbK Qa0 Qee Qff QbY QQ Qda Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs Qbc QBt Qbt Qd8 QfC QCG Qab Qai QpR Qjb Qaf QfO Qao Qde QJ Qfj QCl Qac Qag QlA QbG QBU Qfo Qfk QbB QhG Qaa QaG Qg0 Qvc QG Qt4 QBB QcG QbJ Qlh Qad QFz QDg QFE Qam QpY QbU Qse Qae Qw3 QBn QhV QCi QCV QFi.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp. Open Scope N_scope. Local Opaque evaluate Yi. Import Qrm. Import QnN QaP. Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag. Import QJ Qaf QbU Qyg Quv. Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks QDY QDg Qbt.
Import QE8.
Import Parameters.
Import QD1 Qi9.

Import QFu QzB QE3 QFt QH2 Qah QiH.
Import QFM QpI QaZO.
Import QGQ QcqZ QF2.
Open Scope N_scope.
 
Definition w2(f:funname):bool:=YdGh f || YjKm f.












 
End Qcq0.

Module Q4s.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbU Qbw QnG QJ Qbi.

Import Qagq Qvl.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Theorem Yk7r {F} d p:copy_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YKq addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YYE;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YbcY s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y4m.
+ apply YYE;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[copy_store YcaZ].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
cbn[eval]in Read;destruct(eval s src)as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn[mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(is_wf_shape(structs s)One)in Read;try discriminate Read;injection Read as <-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YDQ _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybi _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Definition YcaC {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,Y2Y s dst size ->YKq addr p s.
Lemma YdWk {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@YcaC F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply YaUc,Ordinary|exact(Ycjp dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s(x & Bound & Cur & D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(YXf s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(Yk7r d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Yapp p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Yuo]in NI;rewrite word_add_n2w in NI.
pose proof(Yor _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Yuo]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yor _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Yuo]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Lemma Yk7q {F} dst size addr p q:@YcaC F dst size addr p -> @YcaC F dst size addr q ->
@YcaC F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(Ydor _ _ _ _ P Q)|].
intros s Cur;apply Y4m;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma Yk7p {F} dst size addr g p:@YcaC F dst size addr p -> @YcaC F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(Ydoq _ _ _ _ P)|].
intros s Cur;apply Yc7G;[exact(S s Cur)|apply YYE;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma Ye6k {F} dst size addr p q:@YcaC F dst size addr p ->
(forall s:state 64 F,Y2Y s dst size ->YKq addr q s) ->
forall s:state 64 F,Y2Y s dst size ->YKq addr(Seq p q)s.
Proof. intros(P & L)R s Cur;apply Y4m;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem Yb3B {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YeI(Yh guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply Y9C;intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y2b(strlit "i")(strlit "n")YAh)in Edge end.
unfold Y2b in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(C:Y2Y en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y2Y st dst size ->YKq addr cmd st)by exact(Safe en C q t More)end.
apply(Ye6k dst size addr).
2:{ apply Ye6k;[|apply Ye6k;[|intros st _;apply YYE;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdWk dst size addr true 8)|apply(YdWk dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YAh Y1U guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply Yk7p,Yk7q.
all:first[apply(YdWk dst size addr true 32)|apply(YdWk dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YAh Y1U guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Q4s.

Module QpD.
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
Import Qxf QvL Qxk QfT QcT Qzq QfI QgF QbR QiW Qlb Qah QCb QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qax Qan QZ Qbw QaU Qaj Qcu QcI Qdg Qct QaN QaL Qch Qba Qs1 Qbi Qqj Qss QbK Qa0 Qee Qff QbY QQ Qda Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs Qbc QBt Qbt Qd8 QfC QCG Qab Qai QpR Qjb Qaf QfO Qao Qde QJ Qfj QCl Qac Qag QlA QbG QBU Qfo Qfk QbB QhG Qaa QaG Qg0 Qvc QG Qt4 QBB QcG QbJ Qlh Qad QFz QDg QFE Qam QpY QbU Qse Qae Qw3 QBn QhV QCi QCV QFi.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp. Open Scope N_scope. Local Opaque evaluate Yi. Import Qrm. Import QnN QaP. Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag. Import QJ Qaf QbU Qyg Quv. Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks QDY QDg Qbt.
Import QE8.
Import Parameters.
Import QD1 Qi9.

Import QFu QzB QE3 QFt QH2 Qah QiH.
Import QFM QpI QaZO.
Import QGQ QcqZ QF2.
Import Qcq0 Q4s QGY QbD.
Import list.
Import alist.
Open Scope N_scope.
 
Definition YjEx(f:funname):bool:=bool_decide(f=strlit "memcpy").
Lemma YaCq:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YaaK {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d src n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma YaPp {F}(s:state 64 F)args q ls rt a:code s=Yi ->entry_call s(strlit "memcpy")args q ls rt ->
YaaK s args a ->YeI q(set_locals ls(dec_clock s))a.
Proof.
intros C(vs & A & L & _)Ok.
unfold lookup_code in L;rewrite C,YaCq in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn[List.map]in B.
destruct(Ya8d _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(Ya8d _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1).
destruct(Ya8d _ _ _ _ B1)as(y2 & r2 & -> & S2 & B2);rewrite(YeZn _ _ B2)in A.
cbn[snd]in S0,S1,S2;destruct(Ye4 y0(eq_sym S0))as(d & ->);destruct(Ye4 y1(eq_sym S1))as(sr & ->);
destruct(Ye4 y2(eq_sym S2))as(n & ->).
destruct(Ok d sr n A)as(Fit & Room & Sep).
apply(Yb3B _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
Definition w3(f:funname):bool:=w2 f || YjEx f.












 
End QpD.

Module QrQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 


Lemma Yi1e(ev rec a:word 64):YG ev ->w2n rec+104<=w2n ev ->hcell ev a ->w2n rec+8<=w2n a.
Proof.
intros Fr B Ha;destruct(Yf57 ev a Ha)as(j & -> & J);pose proof(off_le ev Fr j ltac:(lia))as L.
destruct(YsU ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma two_word_entry {F}(x:state 64 F)f args p ls rt b(pv v:panSem.v 64):code x=Yi ->
FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(b,One)) ->entry_call x f args p ls rt ->
extra.OPT_MMAP(eval x)args=Some[pv;v] ->p=b /\FLOOKUP ls(strlit "p")=Some pv.
Proof.
intros C D(vs & A' & L & _)A;rewrite A in A';injection A' as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
split;[reflexivity|cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.






 
Section CoreSites5.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Dd:decls_good Yclc root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Gd:Yuq Yclc start.
Hypothesis Es:YJK start.
Hypothesis Fr:YG ev.
Hypothesis RawRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->Yi5 de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YN0 Ybee root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YJ site f args ->reached root start site x ->YdS(w2n rec)(globals x).
Hypothesis HeapKeep:forall site f args(x:state 64 F)p ls rt o z,hk4 f=true ->YJ site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
forall a,hcell ev a ->memory z a=memory x a.




End CoreSites5.
End QrQ.

Module Qrr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qae Qaw Qat QbL.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem Yauw {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yi ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdK(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
change(w2n Yy)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.




 
End Qrr.

Module Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qae Qaw Qat QbL Qrr Qcw Qbz QpD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Inductive lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->lchild(Dec x sh e p)s p(set_var x val s)
| l_seql p q s:lchild(Seq p q)s p s
| l_seqr p q s u:evaluate(p,s)=(None,u) ->lchild(Seq p q)s q u
| l_branch g p q s w:eval s g=Some(ValWord w) ->lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->lchild(While g p)s p(dec_clock s)
| l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
lchild(While g p)s(While g p)u
| l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma YwQ {F} p(s:state 64 F)q u:lchild p s q u ->child_run p s q u.
Proof. destruct 1;econstructor;eassumption. Qed.
Lemma YaGf {F} p(s:state 64 F)q u:child_run p s q u ->
lchild p s q u \/exists f args ls rt,YJ p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
| lr0:lreach root start root start
| lrs p s q u:lreach root start p s ->lchild p s q u ->lreach root start q u.
Lemma Yac {F} root(start:state 64 F)q u:lreach root start q u ->reached root start q u.
Proof. induction 1 as[|p s q u R IH L];[apply reached_root|exact(reached_child _ _ _ _ _ _ IH(YwQ _ _ _ _ L))]. Qed.
 
Theorem YNI {F} root(start:state 64 F)q u:reached root start q u ->
lreach root start q u \/exists p s f args b ls rt,reached root start p s /\YJ p f args /\entry_call s f args b ls rt /\
lreach b(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply lr0.
- destruct(YaGf p s q u Edge)as[L|(f & args & ls & rt & Here & En & ->)].
+ destruct IH as[A|(p0 & s0 & f & args & b & ls & rt & R0 & H0 & E0 & A)];[left;exact(lrs _ _ _ _ _ _ A L)|].
right;exists p0,s0,f,args,b,ls,rt;repeat split;try assumption;exact(lrs _ _ _ _ _ _ A L).
+ right;exists p,s,f,args,q,ls,rt;repeat split;try assumption;apply lr0.
Qed.
Lemma YcV {F} root(start:state 64 F)q u:code start=Yi ->lreach root start q u ->code u=Yi.
Proof. intros C R;exact(YN _ _ C _ _(Yac _ _ _ _ R)). Qed.
 


Definition kl(pr:varname->bool)(env:list(varname*varname)):=filter(fun e=>pr(fst e)&&pr(snd e))env.
Definition neqv(y:varname)(k:varname):bool:=negb(bool_decide(k=y)).
Definition pmem(x n:varname)(env:list(varname*varname)):bool:=existsb(fun e=>bool_decide(fst e=x)&&bool_decide(snd e=n))env.
Definition Yflb(env:list(varname*varname))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "memcpy")then match args with[Var Local x;_;Var Local n]=>pmem x n env |_=>true end else true.
Definition envdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*varname)):=
let e':=kl(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[Var Local n]=>if bool_decide(n=y)then e' else(y,n)::e' |_=>e' end else e'.
Fixpoint ab(env:list(varname*varname))(p:prog 64):bool:=match p with
| Seq a b=>ab env a && ab(kl(fun k=>keeps_local k a)env)b
| If _ a b=>ab env a && ab env b
| While _ b=>ab(kl(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ab(kl(neqv y)env)b
| DecCall y _ f args b=>Yflb env f args && ab(envdc y f args env)b
| panLang.Call o f args=>Yflb env f args && match o with Some(_,Some(_,(key,h)))=>ab(kl(neqv key)env)h |_=>true end
| _=>true end.








Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma Yru y k:neqv y k=true ->y<>k.
Proof. unfold neqv;intros H E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. Qed.








End Tracker.
End Qa3.

Module Qd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx CoreSites3 QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qae Qaw Qat QbL Qrr Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma lreach_first {F} p(s:state 64 F)q u:lreach p s q u ->(q=p /\u=s) \/exists r w,lchild p s r w /\lreach r w q u.
Proof.
induction 1 as[|p0 s0 q u R IH L];[left;auto|].
destruct IH as[(-> & ->)|(r & w & L0 & R0)];right;[exists q,u;split;[exact L|apply lr0]|exists r,w;split;[exact L0|exact(lrs _ _ _ _ _ _ R0 L)]].
Qed.
Lemma Ynb {F} k sh f args tl(s:state 64 F)q u:lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|eassumption]]].
Qed.
Lemma lreach_seq {F} a b(s:state 64 F)q u:lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach b w q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;assumption].
Qed.
Lemma Yar0 {F} g a b(s:state 64 F)q u:lreach(If g a b)s q u ->
(q=If g a b /\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists w0;split;assumption.
Qed.
Lemma lreach_plain {F} o f args(s:state 64 F)q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma YGB {F} o f args(s:state 64 F)q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args /\u=s.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma YLq {F} p(s:state 64 F)q u:(forall r w,~lchild p s r w) ->lreach p s q u ->q=p.
Proof. intros N R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|destruct(N r w L)]. Qed.
 
Lemma YAp {F}(s z:state 64 F)f args body ls rt r:arithmetic_reader 5 f=true ->code s=Yi ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s /\globals z=globals s.
Proof.
intros Rd C(vs & _ & L & _)E;rewrite C in L.
pose proof(YbP 5 f Rd vs body ls rt L(set_locals ls(dec_clock s))z r C E)as MG.
exact(conj(f_equal fst MG)(f_equal snd MG)).
Qed.
Lemma YgD6 {F}(s z:state 64 F)(ev sp:word 64)body ls rt v:mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 16=panSem.Word sp ->entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\(forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a) /\Yj z ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros M Fr Ev S En E.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Read:eval(set_locals ls(dec_clock s))(Ya7(strlit "ev")16)=Some(ValWord sp)).
{ apply(YeC _ ev 16 sp Ev);[apply(Yca _ ev 16 Me Fr);[lia|reflexivity]|exact S]. }
destruct(YDF(set_locals ls(dec_clock s))z ev sp v Ev Read E)as(G & S16 & Rest);exact(conj G(conj Rest S16)).
Qed.
Lemma Ylx {F}(s z:state 64 F)k v x:x<>k ->FLOOKUP(locals(set_var k v(set_locals(locals s)z)))x=FLOOKUP(locals s)x.
Proof. intro N;rewrite YgK by(intro E;exact(N(eq_sym E)));reflexivity. Qed.
Lemma Yr9 {F}(s z:state 64 F)k v:FLOOKUP(locals(set_var k v(set_locals(locals s)z)))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma YpR {F}(s:state 64 F)f args body ls rt params b0 r0 vs:code s=Yi ->
FLOOKUP Yi f=Some(params,(b0,r0)) ->entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->
body=b0 /\ls=FEMPTY |++ ZIP(List.map fst params,vs).
Proof.
intros C D(vs' & A & L & _)A';rewrite A' in A;injection A as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L;intros;subst;auto|discriminate L].
Qed.
Lemma YcTK {F} g x e(s t:state 64 F):evaluate(If g(Raise x e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try(intro E;injection E as E _;discriminate E).
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|intro E;injection E;intros;subst;reflexivity].
destruct(FLOOKUP _ _),(eval s e);try(intro E;injection E as E _;discriminate E);destruct(_ && _)%bool;intro E;injection E as E _;discriminate E.
Qed.
Ltac notsite Here:=cbn[YJ]in Here;first[(let Hf:=fresh in destruct Here as[Hf _];discriminate Hf)|exact(False_ind _ Here)].
Section RdcWalk.
Context {F:Type}(e:state 64 F)(ev mem cur cap:word 64).
Definition Wst(g:fmap mlstring(panSem.v 64))(s:state 64 F):=code s=Yi /\mapped s /\globals s=g /\
Yj s ev 24=panSem.Word mem /\Yj s ev 32=panSem.Word cur /\Yj s ev 40=panSem.Word cap.
Lemma W_reader g(s:state 64 F)f args b ls rt k v z:Wst g s ->arithmetic_reader 5 f=true ->entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\memory z=memory s.
Proof.
intros(C & M & G & C24 & C32 & C40)Rd En E;destruct(YAp s z f args b ls rt _ Rd C En E)as(Mz & Gz).
split;[|exact Mz].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YP _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yj;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Lemma W_pop g(s:state 64 F)b ls rt k v z sp0:Wst g s ->YG ev ->FLOOKUP g(strlit "ev")=Some(ValWord ev) ->
Yj s ev 16=panSem.Word sp0 ->entry_call s(strlit "stack_pop")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Wst g(set_var k v(set_locals(locals s)z)) /\Yj(set_var k v(set_locals(locals s)z))ev 16=panSem.Word(sp0-n2w 1)%w /\
memory z(ev+n2w 64)%w=memory s(ev+n2w 64)%w.
Proof.
intros(C & M & G & C24 & C32 & C40)Fr Ev S16 En E.
destruct(YgD6 s z ev sp0 b ls rt v M Fr ltac:(rewrite G;exact Ev)S16 En E)as(Gz & Rest & N16).
pose proof(off_ne ev Fr)as NO.
split;[|split;[exact N16|apply Rest;apply NO;lia]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YP _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yj in *;cbn[memory set_var set_locals];rewrite !Rest by(apply NO;lia);repeat split;assumption.
Qed.
End RdcWalk.
Lemma mmap3 {A B}(f:A->option B)x0 x1 x2 y0 y1 y2:extra.OPT_MMAP f[x0;x1;x2]=Some[y0;y1;y2] ->f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2);intro H;try discriminate H;injection H as -> -> ->;auto. Qed.
Lemma YjMN {F} p(s:state 64 F):match p with Raise _ _|panLang.Skip|panLang.Return _=>True|_=>False end ->forall r w,~lchild p s r w.
Proof. intros H r w L;destruct L;contradiction. Qed.


 
End Qd9.

Module QdlW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE QoA QoO Qna.

Import Parameters.
Import QfI Qci Qbu QBh Qab.
Import Qbd9.
Import QZ Qaa.

Import QcA.
Import QaCx Qm2 QoA QU Qd9 QaUi QaXB Qaw QJ.
Import Qch QaU Qax Qaqg QG Qao.
 




 


Definition YiKl(f:funname):bool:=bool_decide(f=strlit "_node_rlp_finish").
Definition YhUv(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YiKl f|_=>false end.




 




 
End QdlW.

Module QcgL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH9.
Import Qx7.
Lemma YkaO {F} key limit test body:
framed key body=true -> @YaaH F key limit body ->
@YaaH F key limit(While test body).
Proof.
intros Fr Run s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s test)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s))as[o u]eqn:H.
pose proof(Run(dec_clock s)u base o M K Room H a Low)as Mem.
pose proof(evaluate_clock _ _ _ _ H)as Spent;cbn[clock set_clock dec_clock]in Spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
all: assert(Ku:Ya u key base)by(unfold Ya;rewrite(Ybl _ _ Fr _ _ _ H Logic.I);exact K);
rewrite(IH(clock u)ltac:(lia)u eq_refl t base r(YP _ _ _ _ H M)Ku Room E a Low);exact Mem.
Qed.

Definition YawU:=strlit "out".
Definition YeKx(p:prog 64):=match p with
|Call(Some(None,None))f(Var Local k::_)=>
bool_decide(k=YawU) &&
(bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_add_affine"))
|_=>false end.
Lemma YfnD {F}:@YdMo F(strlit "ec_add_affine").
Proof.
intros base vs body ls sh L;set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP Yi(strlit "ec_add_affine")=Some([(pt,One);(strlit "ax",wide);(strlit "ay",wide)],(Yh guestFn_ec_add_affine,One)))by(vm_compute;reflexivity).
destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->);split;[|apply Yizb].
destruct vs as[|v[|w rest]];cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YjKP {F} p:YeKx p=true ->@YaaH F YawU 95 p.
Proof.
destruct p;cbn[YeKx];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K & Ok);apply bool_decide_spec in K;subst;apply Yeul.
apply Bool.orb_true_iff in Ok as[D|A];[apply bool_decide_spec in D;subst;apply Ye5y;reflexivity|apply bool_decide_spec in A;subst;apply YfnD].
Qed.
Definition YgqQ p:=YeKx p || arithmetic_body(arithmetic_function 4)p.
Lemma YjKL {F} p:YgqQ p=true ->@YaaH F YawU 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YjKP,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a)
(YRz _(@YsA F 4)_ B _ _ _(proj1 M)E)).
Qed.
Fixpoint first_while(p:prog 64):option(prog 64):=match p with
|While _ _=>Some p
|Seq h t|If _ h t=>match first_while h with Some loop=>Some loop|None=>first_while t end
|Dec _ _ _ t|DecCall _ _ _ _ t=>first_while t
|_=>None end.
Definition YcYu:=match first_while(Yh guestFn_ec_mul2)with Some p=>p|None=>Skip end.
Theorem YjKM {F}:@YaaH F YawU 95 YcYu.
Proof.
apply YkaO;[vm_compute;reflexivity|].
apply(Yb3j YawU 95 YgqQ(arithmetic_function 4) (@YjKL F) (@YsA F 4)).
vm_compute;reflexivity.
Qed.
End QcgL.

Module QcgM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH9.
Import Qx7.
Import QcgL.
Definition YgDL f:=
Ye5z f || (bool_decide(f=strlit "ec_add_affine") ||
(bool_decide(f=strlit "ec_to_affine") || bool_decide(f=strlit "ec_set_infinity"))).
Theorem YkaL {F} f:YgDL f=true ->@YdMo F f.
Proof.
intro H;apply Bool.orb_true_iff in H as[S|H];[apply Ye5y,S|].
apply Bool.orb_true_iff in H as[A|H];[apply bool_decide_spec in A;subst;apply YfnD|].
apply Bool.orb_true_iff in H as[A|I].
- apply bool_decide_spec in A;subst;intros base vs b ls sh L.
assert(D:FLOOKUP Yi(strlit "ec_to_affine")=Some([(pt,One)],(Yh guestFn_ec_to_affine,One)))by(vm_compute;reflexivity).
destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->);split;[|apply YfSx].
destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- apply bool_decide_spec in I;subst;intros base vs b ls sh L.
assert(D:FLOOKUP Yi(strlit "ec_set_infinity")=Some([(pt,One)],(Yh guestFn_ec_set_infinity,One)))by(vm_compute;reflexivity).
destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->);split.
+ destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply(YeRP _ _ _ _ _(or_introl eq_refl));eassumption || lia.
Qed.

Definition YeRO key(p:prog 64):=match p with
|Call(Some(None,None))f(Var Local k::_)=>bool_decide(k=key) && YgDL f
|_=>false end.
Lemma YkaH {F} key p:YeRO key p=true ->@YaaH F key 95 p.
Proof.
destruct p;cbn[YeRO];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K & Ok);apply bool_decide_spec in K;subst;apply Yeul,YkaL,Ok.
Qed.
Definition YdMr key depth p:=YeRO key p || arithmetic_body(arithmetic_function depth)p.
Lemma YdMs {F} key depth p:YdMr key depth p=true ->@YaaH F key 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YkaH,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a)
(YRz _(@YsA F depth)_ B _ _ _(proj1 M)E)).
Qed.
Theorem YinX {F}:@YaaH F(strlit "out")95(Yh guestFn_secp256k1_decompress_r).
Proof.
apply(Yb3j _ 95(YdMr(strlit "out")7) (arithmetic_function 7)
(@YdMs F _ 7) (@YsA F 7)).
vm_compute;reflexivity.
Qed.
End QcgM.

Module Qtm.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Qdu QlL.
Import QqT QfI Qmb.
Fixpoint arithmetic_prefix(mark:prog 64->bool) (p:prog 64):bool :=
if mark p then true else match p with
|Seq a b=>arithmetic_body(arithmetic_function 4)a && arithmetic_prefix mark b
|Dec _ _ _ b=>arithmetic_prefix mark b
|DecCall _ _ f _ b=>arithmetic_function 4 f && arithmetic_prefix mark b
|_=>false end.
Lemma Y4V {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->arithmetic_prefix mark p=true ->code s=Yi ->
Yx u=Yx s.
Proof.
induction 1;intros Check C;[reflexivity| | |].
- cbn[arithmetic_prefix]in Check;rewrite H in Check;exact(IHcaller_path Check C).
- cbn[arithmetic_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(A & B).
exact(eq_trans(IHcaller_path B(eq_trans(evaluate_code_invariant _ _ _ _ H0)C))
(YRz _(@YsA F 4)_ A _ _ _ C H0)).
- cbn[arithmetic_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(A & B).
destruct H0 as(vs & Args & L & Clock);rewrite C in L.
exact(eq_trans(IHcaller_path B(eq_trans(evaluate_code_invariant _ _ _ _ H1)C))
(YsA 4 _ A _ _ _ _ L(set_locals ls(dec_clock s))mid _ C H1)).
Qed.
Definition sender_body:=match YsE with Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition YB1:=DecCall(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body.
Example sender_path:prefix_target(Yfy "sender")[tx_key]YsE=Some YB1.
Proof. reflexivity. Qed.
Example chain_id_prefix_read_only:arithmetic_prefix(Yfy "sender")YsE=true.
Proof. vm_compute;reflexivity. Qed.
End Qtm.

Module QcVy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH9.
Import Qx7.
Import QcgL.
Import QcgM QaM QJ Qe7 Qtm.
Fixpoint lower_prefix(mark:prog 64->bool)key depth(p:prog 64):=if mark p then true else
match p with
|Dec k _ _ t=>negb(bool_decide(key=k)) && lower_prefix mark key depth t
|Seq h t=>framed key h && lower_check key(YdMr key depth) (arithmetic_function depth)h && lower_prefix mark key depth t
|DecCall k _ f _ t=>negb(bool_decide(key=k)) && arithmetic_function depth f && lower_prefix mark key depth t
|_=>false end.
Theorem YjAt {F} mark key depth q(u:state 64 F)p s:
caller_path mark q u p s -> lower_prefix mark key depth p=true ->forall base,
mapped s ->Ya s key base ->w2n base+95<dimword 64 ->
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
induction 1;intros Check base M K Room cell Low;[reflexivity| | |];
cbn[lower_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(Front & Rest).
- assert(Ne:key<>k)by(intro Eq;assert(Q:bool_decide(key=k)=true)by(apply bool_decide_spec;exact Eq);rewrite Q in Front;discriminate).
assert(Ku:Ya(set_var k v s)key base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
exact(IHcaller_path Rest base M Ku Room cell Low).
- apply andb_true_iff in Front as(Fr & Run).
pose proof(Yb3j key 95 _ _(@YdMs F key depth) (@YsA F depth)_ Run s mid base None M K Room H0 cell Low)as Mem.
assert(Ku:Ya mid key base)by(unfold Ya;rewrite(Ybl _ _ Fr _ _ _ H0 Logic.I);exact K).
rewrite(IHcaller_path Rest base(YP _ _ _ _ H0 M)Ku Room cell Low);exact Mem.
- apply andb_true_iff in Front as(Fresh & Pure).
assert(Ne:key<>k)by(intro Eq;assert(Q:bool_decide(key=k)=true)by(apply bool_decide_spec;exact Eq);rewrite Q in Fresh;discriminate).
destruct H0 as(vs & Args & L & _);rewrite(proj1 M)in L.
pose proof(YsA depth _ Pure _ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 M)H1)as Data.
assert(Ku:Ya(set_var k v(set_locals(locals s)mid))key base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
rewrite(IHcaller_path Rest base(YP _ _ _ _ H1 M)Ku Room cell Low);exact(f_equal(fun x=>fst x cell)Data).
Qed.
End QcVy.

Module QaBx.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.
Import QAm Qdw QDR Qh2 QcE QhD Qaa.
Lemma YgnA {F} (s t:state 64 F)key size tail hp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(Ybux key size tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=Yi /\Ya u(strlit "mark")hp /\Ya u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w size))) /\
w2n hp+size<=w2n(Yaa hp(n2w size)) /\w2n(Yaa hp(n2w size))<=w2n Yy /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yet in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in * end.
assert(Bytes:Ya alloc(strlit "n")(n2w size))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK alloc z1 _ tmp C Bytes Allocate)as(base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)|]].
unfold Ya,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8(split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
Lemma YjC8 {F} (s t:state 64 F)key size tail hp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(Ybux key size tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=Yi /\Ya u(strlit "mark")hp /\Ya u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w size))) /\
w2n hp+size<=w2n(Yaa hp(n2w size)) /\w2n(Yaa hp(n2w size))<=w2n Yy /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last.
Proof.
intros C Hp Hi Ne Fit Run.
destruct(YgnA s t key size tail hp ret C Hp Hi Ne Fit Run)as
(u & last & E & Cu & Mark & Buffer & Mem & G & Room & Top & Local & Gt & Mt & _).
exists u,last;repeat first[assumption|split].
Qed.
Lemma Yc5g {F} (s t:state 64 F)hp:
code s=Yi ->Ya s(strlit "mark")hp ->evaluate(YbBW,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t=memory s.
Proof.
intros C Mark E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Mark in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,YbfC in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(A:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YeZu entry z hp rv A B)as(G & W);split;[change(globals(set_locals(locals s)z))with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|exact W].
Qed.

Definition Yg7e:=match YdNS with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ after))=>after|_=>Skip end.
Theorem YkjF {F} (s t:state 64 F)hp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Y6i,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros C Hp Hi E;destruct(YjC8 s t(strlit "h")32 YdNS hp ret C Hp Hi ltac:(discriminate)eq_refl E)
as(u & last & Tail & Cu & Mark & _ & _ & _ & _ & _ & _ & G & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & recid & mid & finish & Args & Look & Sign & T1 & ->).
lazymatch type of T1 with evaluate(_,?a)=_=>set(u1:=a)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ T1)as(vs2 & pc2 & ls2 & sh2 & ok & mid2 & fin2 & Args2 & Look2 & Secp & T2 & ->).
lazymatch type of T2 with evaluate(_,?a)=_=>set(u2:=a)in * end.
destruct(YaB YbBW Yg7e u2 fin2 ret eq_refl T2)as(v & Release & End).
assert(C1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sign)Cu).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Secp)C1).
assert(M2:Ya u2(strlit "mark")hp)by(unfold u2,u1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Mark).
destruct(Yc5g u2 v hp C2 M2 Release)as(Restored & _).
pose proof(Qa2.YbD(strlit "heap_ptr")_(@Qa2.Ybw F _ 1)Yg7e eq_refl v fin2 _
(eq_trans(evaluate_code_invariant _ _ _ _ Release)C2)End)as Effect.
rewrite G;exact(eq_trans Effect Restored).
Qed.
End QaBx.

Module Qla.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH9.
Import Qx7.
Import QcgL.
Import QcgM QaM QJ Qe7 Qtm.
Import QcVy QAm QaBx QnW QaB QDR Qav Qhj Qa8 Qfk Qbl Qaa QcE Qae.
Import QhF QnH Qc7 QZ Qbc.
Definition YNh:=strlit "out".
Definition YeN0(p:prog 64):=match p with
|Store addr _=>match YyK YNh addr with Some d=>d<=?31|None=>false end
|_=>false end.
Lemma YjYt {F} p:YeN0 p=true ->@YaaH F YNh 31 p.
Proof.
destruct p;try discriminate;cbn[YeN0].
destruct(YyK YNh e)as[off|]eqn:A;[|discriminate].
intros Le s t base r M Ptr Fit E cell Low;apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YamU _ _ _ _ _ A Ptr)in E.
destruct(eval s e0);[|injection E as <- <-;reflexivity].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as <- <-;reflexivity].
injection E as <- <-;assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yq by lia;lia).
exact(stores_above _ _ _ _ _ B W cell Low).
Qed.
Definition YheP p:=YeN0 p || arithmetic_body(arithmetic_function 2)p.
Lemma YlrR {F} p:YheP p=true ->@YaaH F YNh 31 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YjYt,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a)
(YRz _(@YsA F 2)_ B _ _ _(proj1 M)E)).
Qed.
Definition YauE:=Yh guestFn_u256_to_be32.
Definition YaG8:=match YauE with Seq p _=>p|_=>Skip end.
Definition YdX5:=match YauE with Seq _ p=>p|_=>Skip end.
Lemma YiI3 {F}:@YaaH F YNh 31 YaG8.
Proof.
apply(Yb3j _ 31 YheP(arithmetic_function 2) (@YlrR F) (@YsA F 2)).
vm_compute;reflexivity.
Qed.
Lemma YjXV {F} (s t:state 64 F)base off value tail ret:
off<=24 ->code s=Yi ->Ya s YNh base ->w2n base+32<=dimword 64 ->
evaluate(Seq(Call(Some(None,None))(strlit "st_be64")[YbJs YNh off;value])tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=Yi /\Ya u YNh base /\ YML s u(w2n base)32 /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Bound C P Fit E.
assert(D:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
pose proof(YaWO s YNh off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
destruct(YaTG _ _ _ _ _ _ _ _ _ _ _ D C Ptr ltac:(intros st z rv Cst Arg H;apply(st_be64_writes st z(base+n2w off)%w rv(w2n base)32);assumption || (rewrite Loc;lia))E)
as(u & L & Cu & W & Run).
exists u;split;[exact Cu|split;[unfold Ya;rewrite L;exact P|auto]].
Qed.
Lemma Yg8v {F} (s t:state 64 F)base ret:
code s=Yi ->Ya s YNh base ->w2n base+32<=dimword 64 ->
evaluate(YdX5,s)=(Some(panSem.Return ret),t) ->YML s t(w2n base)32.
Proof.
intros C P Fit E.
Ltac limb off := match goal with H:evaluate(_,?st)=_,Code:code ?st=Yi,K:Ya ?st YNh ?base |- _ =>
let u:=fresh "u" in let Cu:=fresh "Code" in let Pu:=fresh "Ptr" in let W:=fresh "Write" in let T:=fresh "Tail" in
destruct(YjXV st _ base off _ _ _ ltac:(lia)Code K ltac:(assumption)H)as(u & Cu & Pu & W & T);clear H;eapply Yais;[exact W|]end.
limb 0;limb 8;limb 16;limb 24;eapply YbxY;eassumption.
Qed.
Theorem YizM {F} (s t:state 64 F)base ret:
mapped s ->Ya s YNh base ->w2n base+32<=dimword 64 ->
evaluate(YauE,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros M Ptr Fit E cell Low;change(evaluate(Seq YaG8 YdX5,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaG8,s))as[o u]eqn:H.
pose proof(YiI3 s u base o M Ptr ltac:(lia)H cell ltac:(lia))as Fast.
destruct o;[injection E as _ <-;exact Fast|].
assert(Pu:Ya u YNh base)by(unfold Ya;rewrite(Ybl YNh YaG8 eq_refl _ _ _ H Logic.I);exact Ptr).
destruct(Yg8v _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ H)(proj1 M))Pu Fit E)as(_ & Rest).
rewrite(Rest cell(or_introl Low));exact Fast.
Qed.
End Qla.

Module Qmt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qla Qfe Qak QaF QaJ Qbd QmM Qac QHC Qat QaC Qcw Ql4.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma Yea7 {F} k args q(s t:state 64 F)v:code s=Yi ->
evaluate(Seq(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args)q,s)=(Some(panSem.Return v),t) ->
exists u x,memory u=memory s /\globals u=globals s /\code u=Yi /\FLOOKUP(locals u)k=Some(ValWord x) /\
(forall j,j<>k ->FLOOKUP(locals u)j=FLOOKUP(locals s)j) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args,s))as[[r|]u]eqn:Cl in E.
- exfalso;injection E as -> ->.
rewrite evaluate_eqn in Cl;cbn[evaluate_body]in Cl.
destruct(extra.OPT_MMAP _ _);[|discriminate Cl];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate Cl].
destruct(clock s=?0);[discriminate Cl|];rewrite fix_clock_evaluate in Cl.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate Cl.
destruct(negb _);[discriminate Cl|];destruct(is_valid_value _ _ _ _);discriminate Cl.
- destruct(YqM _ _ _ _ _ Cl)as(vs & pc & ls & sh & val & z & A & L & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(YdkJ _ _ _ Run)as(x & ->).
pose proof(YeeA(set_locals ls(dec_clock s))_ _ C Run)as Frame.
exists(set_var k(ValWord x)(set_locals(locals s)z)),x.
split;[cbn[memory set_var set_locals];exact(f_equal(@memory 64 F)Frame)|].
split;[cbn[globals set_var set_locals];exact(f_equal(@globals 64 F)Frame)|].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C|].
split;[apply YaS|].
split;[intros j N;rewrite YgK by(intro E0;exact(N(eq_sym E0)));reflexivity|exact E].
Qed.
Lemma YdDX {F}(s t:state 64 F)w q base off x ret:off<=24 ->w2n base+32<=dimword 64 ->
Ya s YNh base ->Ya s w x ->
evaluate(Seq(panLang.Store(YbJs YNh off)(Var Local w))q,s)=(Some(panSem.Return ret),t) ->
exists u,YML s u(w2n base)32 /\locals u=locals s /\code u=code s /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Bd Fit P W E.
destruct(YcM _ _ _ _ _ _ E)as(u & Write & Tail).
pose proof(YaWO s YNh off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
destruct(YbE s u _ _ _ x Ptr(W:eval s(Var Local w)=Some(ValWord x))Write)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Write)as(Lu & Gu).
exists u;split;[|split;[exact Lu|split;[exact(evaluate_code_invariant _ _ _ _ Write)|exact Tail]]].
split;[exact Gu|intros a A;apply Other;intro Eq;subst a;rewrite Loc in A;lia].
Qed.
Lemma YcNs {F} k sh f args tl(s t:state 64 F):Ql4.ends_in_return tl=true ->evaluate(DecCall k sh f args tl,s)<>(None,t).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(tl,_))as[[o|]z']eqn:T;[discriminate E|exact(Yctb tl Q _ _ T)].
Qed.
Definition Ycfm:prog 64:=match YaG8 with If _ p _=>p |_=>panLang.Skip end.
Lemma Yd44 {F}(s u:state 64 F)b n:memory u=memory s ->globals u=globals s ->YML s u b n.
Proof. intros M G;split;[exact G|intros a _;rewrite M;reflexivity]. Qed.
Lemma Yhz0 {F}(s t:state 64 F)base ret:code s=Yi ->Ya s YNh base ->w2n base+32<=dimword 64 ->
evaluate(Ycfm,s)=(Some(panSem.Return ret),t) ->YML s t(w2n base)32.
Proof.
intros C P Fit E;cbv[Ycfm YaG8 YauE Yh guestFn_u256_to_be32 body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u0 & _ & L & Call & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(YdkJ _ _ _ Call)as(x & ->).
pose proof(YeeA(set_locals ls(dec_clock s))_ _ C Call)as Frame.
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in Run end.
assert(P0:Ya st0 YNh base)by(unfold st0;apply Yav;[discriminate|exact P]).
assert(W0:Ya st0(strlit "w")x)by apply YaS.
assert(C0:code st0=Yi)by(unfold st0;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(Ws:YML s st0(w2n base)32)by(apply Yd44;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@globals 64 F)Frame)]).
clearbody st0.
destruct(YdDX st0 _ _ _ base 0 x ret ltac:(lia)Fit P0 W0 Run)as(u1 & W1 & L1 & C1 & R1).
rewrite C0 in C1.
destruct(Yea7 _ _ _ u1 _ _ C1 R1)as(u2 & x2 & M2 & G2 & C2 & H2 & K2 & R2).
assert(P2:Ya u2 YNh base)by(unfold Ya;rewrite K2 by discriminate;unfold Ya in P0;rewrite L1;exact P0).
destruct(YdDX u2 _ _ _ base 8 x2 ret ltac:(lia)Fit P2 H2 R2)as(u3 & W3 & L3 & C3 & R3).
rewrite C2 in C3.
destruct(Yea7 _ _ _ u3 _ _ C3 R3)as(u4 & x4 & M4 & G4 & C4 & H4 & K4 & R4).
assert(P4:Ya u4 YNh base)by(unfold Ya;rewrite K4 by discriminate;rewrite L3;exact P2).
destruct(YdDX u4 _ _ _ base 16 x4 ret ltac:(lia)Fit P4 H4 R4)as(u5 & W5 & L5 & C5 & R5).
rewrite C4 in C5.
destruct(Yea7 _ _ _ u5 _ _ C5 R5)as(u6 & x6 & M6 & G6 & C6 & H6 & K6 & R6).
assert(P6:Ya u6 YNh base)by(unfold Ya;rewrite K6 by discriminate;rewrite L5;exact P4).
destruct(YdDX u6 _ _ _ base 24 x6 ret ltac:(lia)Fit P6 H6 R6)as(u7 & W7 & L7 & C7 & R7).
pose proof(YbxY _ _ _ _(w2n base)32 R7)as W8.
assert(Wt:YML s u0(w2n base)32).
{ eapply Yais;[exact Ws|eapply Yais;[exact W1|eapply Yais;[exact(Yd44 _ _ _ _ M2 G2)|
eapply Yais;[exact W3|eapply Yais;[exact(Yd44 _ _ _ _ M4 G4)|eapply Yais;[exact W5|
eapply Yais;[exact(Yd44 _ _ _ _ M6 G6)|eapply Yais;[exact W7|exact W8]]]]]]]]. }
destruct Wt as(Gt & Mt);split;[unfold YcP;cbn[globals set_locals];exact Gt|intros a A;unfold YcP;cbn[memory set_locals];exact(Mt a A)].
Qed.
Theorem YaSo {F}(s t:state 64 F)base ret:code s=Yi ->Ya s YNh base ->w2n base+32<=dimword 64 ->
evaluate(YauE,s)=(Some(panSem.Return ret),t) ->YML s t(w2n base)32.
Proof.
intros C P Fit E;change(evaluate(Seq YaG8 YdX5,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaG8,s))as[o u]eqn:H.
pose proof H as H0;cbv[YaG8 YauE Yh guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;
try(injection H0 as <- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(Ycfm,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(Yhz0 s t base ret C P Fit H0)|].
exfalso;cbv[Ycfm YaG8 YauE Yh guestFn_u256_to_be32 body]in H0;refine(YcNs _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as <- <-.
exact(Yg8v s t base ret C P Fit E).
Qed.
 


 
End Qmt.

Module Qnf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a && nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) && nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) && match k with Some(_,Some(_,(_,h)))=>nocall f h |_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F)q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F)q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~YJ q f args.
Proof.
destruct q;cbn[nocall YJ];intros N H;try exact H;destruct H as[-> _];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F)q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p /\u=s) \/exists v,eval s e=Some v /\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
 
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F)k v:code s=Yi ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key /\code(set_var k v(set_locals(locals s)z))=Yi.
Proof.
intros C(vs & _ & L & _)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(Ybw key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma Ylij {F} key d c(s w:state 64 F)r:code s=Yi ->
evaluate(c,s)=(r,w) ->call_global_check key(preserves_key key d)c=true ->FLOOKUP(globals w)key=FLOOKUP(globals s)key /\code w=Yi.
Proof.
intros C E P;split;[exact(YbD key _(Ybw key d)c P s w r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma Yjm0 {F}(w:state 64 F)v va o kv:FLOOKUP(globals w)(strlit "evm_key_buf")=Some v ->
extra.OPT_MMAP(eval(set_var(strlit "key")v w))[Var Local kv;Var Local(strlit "key")]=Some[va;ValWord o] ->
FLOOKUP(globals w)(strlit "evm_key_buf")=Some(ValWord o).
Proof.
intros G A;cbn[extra.OPT_MMAP]in A.
destruct(eval _(Var Local kv));[|discriminate A].
assert(Lk:eval(set_var(strlit "key")v w)(Var Local(strlit "key"))=Some v).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. }
rewrite Lk in A;injection A as _ ->;exact G.
Qed.


Ltac kb_tail R Here:=apply(nocall_reach(strlit "u256_to_be32"))in R;[exact(False_ind _(nocall_site _ _ _ R Here))|vm_compute;reflexivity].
Ltac kb_dc R Here G C:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in
destruct(Ynb _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & v & z & En & E & _ & R')];[notsite Here|];
let P:=fresh "P" in lazymatch type of R' with lreach _(set_var ?k _ _)_ _=>pose proof(dc_gkeep(strlit "evm_key_buf")8 _ _ _ _ _ _ _ _ k v C En E)as P end;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_call R Here G C:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Rl|(w & E & R')]];[notsite Here|apply lreach_plain in Rl;rewrite Rl in Here;notsite Here|];
let P:=fresh "P" in pose proof(Ylij(strlit "evm_key_buf")8 _ _ _ _ C E)as P;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_finish R Here G:=
let v:=fresh "v" in let Ev:=fresh "Ev" in let R2:=fresh "R" in let Rl:=fresh "Rl" in let w:=fresh "w" in
destruct(lreach_dec _ _ _ _ _ _ _ R)as[(-> & _)|(v & Ev & R2)];[notsite Here|];
destruct(lreach_seq _ _ _ _ _ R2)as[(-> & _)|[Rl|(w & _ & R3)]];[notsite Here| |kb_tail R3 Here];
apply YGB in Rl;destruct Rl as(-> & ->);cbn[YJ]in Here;destruct Here as[_ <-];
cbn[eval]in Ev;intros va o A;pose proof(Yjm0 _ _ va o _ Ev A)as K;rewrite G in K;injection K as ->;reflexivity.
 
Definition YFM:=[guestFn_op_sload;guestFn_op_sstore;guestFn_op_tload;guestFn_op_tstore].
Theorem YgfC {F} fn(e u:state 64 F)q args kb:List.In fn YFM ->code e=Yi ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->
lreach(Yh fn)e q u ->YJ q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof.
intros In C G R Here;unfold YFM in In;cbn[List.In]in In;unfold Yh in R.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[guestFn_op_sload guestFn_op_sstore guestFn_op_tload guestFn_op_tstore body]in R.
- kb_dc R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_finish R Here G.
- kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
Qed.
 
End Qnf.

Module Qj0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition cb_ok {F}(env:list(varname*N))(s:state 64 F):=forall x c,In(x,c)env ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\w2n p+c<=scratchStart.
Definition ck(pr:varname->bool)(env:list(varname*N)):=filter(fun e=>pr(fst e))env.
Definition cmem(x:varname)(m:N)(env:list(varname*N)):bool:=existsb(fun e=>bool_decide(fst e=x)&&N.leb m(snd e))env.
Definition YfA8(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "u256_to_be32")then match args with[_;Var Local x]=>cmem x 32 env |_=>false end else true.
Definition cbdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*N)):=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[Const w]=>(y,w2n w)::e' |_=>e' end else e'.
Fixpoint cb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>cb env a && cb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>cb env a && cb env b
| While _ b=>cb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>cb(ck(neqv y)env)b
| DecCall y _ f args b=>YfA8 env f args && cb(cbdc y f args env)b
| panLang.Call o f args=>YfA8 env f args && match o with Some(_,Some(_,(key,h)))=>cb(ck(neqv key)env)h |_=>true end
| _=>true end.
Lemma ck_sub pr env x c:In(x,c)(ck pr env) ->In(x,c)env /\pr x=true.
Proof. unfold ck;intro H;apply filter_In in H as(I & P);cbn in P;tauto. Qed.
Lemma YaM1 pr env:ck pr(ck pr env)=ck pr env.
Proof. unfold ck;induction env as[|e0 env IH];cbn;[reflexivity|];destruct(pr(fst e0))eqn:H;cbn;[rewrite H,IH|];reflexivity||exact IH. Qed.
Lemma YchL {F}(s u:state 64 F)env pr:cb_ok env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->cb_ok(ck pr env)u.
Proof. intros O K x c I;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px);exact(O x c I'). Qed.
Section CTracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.




 


End CTracker.


 
End Qj0.

Module Qcq1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QJ QT QN Qae Qat QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdhE {F}(x z:state 64 F)args b ls rt(nv:word 64)v(floor:N):code x=Yi ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\floor<=w2n p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdK(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|split;[exact Low|]].
change(w2n Yy)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Qcq1.

Module Qr8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YhTs {F} g args(s w:state 64 F):evaluate(panLang.Call(Some(None,None))g args,s)<>(Some Continue,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;destruct(negb _);discriminate E.
Qed.
Lemma Yi8m {F} t sh f g args(s u:state 64 F)r iv:t<>strlit "i" ->keeps_local(strlit "i")(panLang.Call(Some(None,None))g args)=true ->
FLOOKUP(locals s)(strlit "i")=Some(ValWord iv) ->
evaluate(DecCall t sh f[] (Seq(panLang.Call(Some(None,None))g args)(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),s)=(r,u) ->
(r=None \/r=Some Continue) ->FLOOKUP(locals u)(strlit "i")=Some(ValWord(iv+n2w 1)%w).
Proof.
intros Nt Kc Li E R.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(clock s=?0);[injection E as <- _;destruct R as[R|R];discriminate R|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try(injection E as <- _;destruct R as[R|R];discriminate R).
all:try(destruct(negb _);injection E as <- _;destruct R as[R|R];discriminate R).
destruct(_ && _)%bool;[|injection E as <- _;destruct R as[R|R];discriminate R].
lazymatch type of E with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[o z']eqn:T end;injection E as <- <-.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite ?fix_clock_evaluate in T.
lazymatch type of T with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[[res2|]w]eqn:Tc end.
{ injection T as <- _;destruct R as[R|R];[discriminate R|injection R as ->;exfalso;exact(YhTs _ _ _ _ Tc)]. }
pose proof(YeV(strlit "i")(_,_)Kc None w Tc(or_introl eq_refl))as Lw;cbn[snd]in Lw.
rewrite YgK in Lw by(intro Q;exact(Nt Q));cbn[locals set_locals]in Lw;rewrite Li in Lw.
rewrite evaluate_eqn in T;cbn[evaluate_body eval extra.OPT_MMAP]in T;rewrite Lw in T.
cbn in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <- Hz|injection T as <- _;destruct R as[R|R];discriminate R].
assert(Lz:FLOOKUP(locals z')(strlit "i")=Some(ValWord(iv+n2w 1)%w)).
{ rewrite<-Hz;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[|contradiction N0;reflexivity].
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(FLOOKUP(locals s)t);cbn[set_locals locals];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Q|_];[exfalso;exact(Nt Q)|exact Lz]).
Qed.
 
Lemma Ye2n {F} root(e:state 64 F)p s q u:lreach root e p s ->lreach p s q u ->
(q=p /\u=s) \/exists r w,lchild p s r w /\lreach root e r w /\lreach r w q u.
Proof.
intros Rt R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
exists r,w;split;[exact L|split;[exact(lrs _ _ _ _ _ _ Rt L)|exact R']].
Qed.
Lemma Ye2m {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros Rt R;destruct(Ye2n _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Lemma rl_seq {F} root(e:state 64 F)a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w /\lreach b w q u.
Proof.
intros Rt R;destruct(Ye2n _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;[assumption|split;assumption]].
Qed.
Lemma rl_dec {F} root(e:state 64 F)x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u ->
(q=Dec x sh ex p /\u=s) \/exists v,eval s ex=Some v /\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros Rt R;destruct(Ye2n _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;exists val;split;[assumption|split;assumption].
Qed.
 
Lemma YcXn {F} g p(s:state 64 F)(Inv:state 64 F->Prop)q u:Inv s ->
(forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y) ->
lreach(While g p)s q u ->(q=While g p /\Inv u) \/exists x w,Inv x /\eval x g=Some(ValWord w) /\w<>n2w 0 /\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> & I1)|(x & w & Ix & G & Nz & Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|apply lr0]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|exact(lrs _ _ _ _ _ _ Rp L)]]].
Qed.
Lemma wmul32(a:word 64):w2n a<=4 ->w2n(a*n2w 32)%w=w2n a*32.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma Ya6u {F}(s:state 64 F)k(iv:word 64):FLOOKUP(locals s)k=Some(ValWord iv) ->
eval s(Panop Mul[Var Local k;Const(n2w 32)])=Some(ValWord(iv*n2w 32)%w).
Proof.
intro L;cbn[eval extra.OPT_MMAP];rewrite L.
reflexivity.
Qed.
Lemma Ylc6 {F}(s:state 64 F)(nt:word 64):FLOOKUP(locals s)(strlit "ntopics")=Some(ValWord nt) ->
extra.OPT_MMAP(eval s)[Op asm.Add[Panop Mul[Var Local(strlit "ntopics");Const(n2w 32)];Const(n2w 8)]]=Some[ValWord(nt*n2w 32+n2w 8)%w].
Proof.
intro L;cbn[extra.OPT_MMAP eval];rewrite L;cbn.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma less_self {F}(s:state 64 F)a b(w x:word 64):FLOOKUP(locals s)a=Some(ValWord w) ->FLOOKUP(locals s)b=Some(ValWord x) ->
eval s(Cmp asm.Less(Var Local a)(Var Local b))=Some(ValWord(if asm.word_cmp asm.Less w x then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma Yf4z {F}(x:state 64 F)(iv nt w:word 64):FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) ->
FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) ->
eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->w2n iv<=w2n nt ->w2n iv<w2n nt.
Proof.
intros Li Ln G Nz Le;rewrite(less_self x _ _ iv nt Li Ln)in G;injection G as G.
assert(Ne:w2n iv<>w2n nt).
{ intro Q;apply w2n_11 in Q;subst iv;cbn[asm.word_cmp]in G.
destruct(word_lt nt nt)eqn:Q;[exact(WORD_LESS_REFL nt Q)|exact(Nz(eq_sym G))]. }
lia.
Qed.
Ltac lg_dc R Rt Here Ln:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(Ye2m _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(b & ls & rt & v & z & En & E & Rt' & R')];[notsite Here|];
lazymatch type of R' with lreach _ ?s1 _ _=>assert(Ln':FLOOKUP(locals s1)(strlit "ntopics")=FLOOKUP(locals s1)(strlit "ntopics"))by reflexivity end;
rewrite Ylx in Ln' at 2 by discriminate;rewrite Ln in Ln';clear R Rt Ln En E;rename R' into R,Rt' into Rt,Ln' into Ln.
Ltac lg_seq R Rt Here Ln:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_seq _ _ _ _ _ _ _ Rt R)as[(-> & _)|[Rl|(w & E & Rt' & R')]];[notsite Here|kb_tail Rl Here|];
lazymatch type of E with evaluate(?a,?s0)=_=>
pose proof(YeV(strlit "ntopics")(a,s0)ltac:(vm_compute;reflexivity)None w E(or_introl eq_refl))as Ln' end;
cbn[snd]in Ln';rewrite Ln in Ln';clear R Rt Ln E;rename R' into R,Rt' into Rt,Ln' into Ln.
 
Import Qcq1.
Theorem YjxX {F}(e u:state 64 F)q args nt(floor:N):code e=Yi ->
FLOOKUP(locals e)(strlit "ntopics")=Some(ValWord nt) ->w2n nt<=4 ->
(forall y sh args tl(s:state 64 F),lreach(Yh guestFn_op_log)e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
lreach(Yh guestFn_op_log)e q u ->YJ q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->floor<=w2n o /\w2n o+32<=scratchStart.
Proof.
intros C Ln Nt HA R Here.
pose proof(lr0(Yh guestFn_op_log)e)as Rt.
unfold Yh in R,Rt,HA;cbn[guestFn_op_log body]in R,Rt,HA.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_seq R Rt Here Ln.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln.
lg_seq R Rt Here Ln;lg_seq R Rt Here Ln.
 
pose proof(YcV _ _ _ _ C Rt)as Cs;pose proof(HA _ _ _ _ _ Rt)as Heap.
destruct(Ye2m _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(ba & lsa & rta & va0 & za & Ena & Ea & Rt2 & R2)];[notsite Here|].
destruct(YdhE _ za _ ba lsa rta(nt*n2w 32+n2w 8)%w va0 floor Cs Ena(Ylc6 _ nt Ln)Heap Ea)as(tp & -> & Low & Bd).
rewrite wadd in Bd by(rewrite wmul32 by exact Nt;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 in Bd by exact Nt;change(w2n(n2w 8:word 64))with 8 in Bd.
set(s2:=set_var(strlit "topics")_ _)in Rt2,R2.
assert(Lt2:FLOOKUP(locals s2)(strlit "topics")=Some(ValWord tp))by exact(Yr9 _ _ _ _).
assert(Ln2:FLOOKUP(locals s2)(strlit "ntopics")=Some(ValWord nt))by(unfold s2;rewrite Ylx by discriminate;exact Ln).
clearbody s2;clear R Rt Heap Ena Ea.
 
destruct(rl_dec _ _ _ _ _ _ _ _ _ Rt2 R2)as[(-> & _)|(vz & Ev0 & Rt3 & R3)];[notsite Here|].
cbn[eval]in Ev0;injection Ev0 as <-.
destruct(rl_seq _ _ _ _ _ _ _ Rt3 R3)as[(-> & _)|[Rw|(w4 & _ & _ & R4)]];[notsite Here| |kb_tail R4 Here].
clear Rt2 R2 Rt3 R3.
set(Inv:=fun x:state 64 F=>FLOOKUP(locals x)(strlit "topics")=Some(ValWord tp) /\FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) /\
exists iv,FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) /\w2n iv<=w2n nt).
assert(I0:Inv(set_var(strlit "i")(ValWord(n2w 0))s2)).
{ split;[rewrite YgK by discriminate;exact Lt2|split;[rewrite YgK by discriminate;exact Ln2|]].
exists(n2w 0);split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
change(w2n(n2w 0:word 64))with 0;lia. }
assert(Step:forall x y r w,Inv x ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->
evaluate(DecCall(strlit "t")(Comb[One;One;One;One])(strlit "stack_pop")[]
(Seq(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "t");Op asm.Add[Var Local(strlit "topics");Panop Mul[Var Local(strlit "i");Const(n2w 32)]]])
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y).
{ intros xq yq rq wq(Lt & Ln' & iv & Li & Le)G Nz _ Ev Rr.
pose proof(Yf4z xq iv nt wq Li Ln' G Nz Le)as Lt'.
assert(NE:Y54 rq)by(destruct Rr as[-> | ->];[left|right;right];reflexivity).
lazymatch type of Ev with evaluate(?pb,_)=_=>
split;[rewrite(YeV(strlit "topics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Lt|];
split;[rewrite(YeV(strlit "ntopics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Ln'|]end.
exists(iv+n2w 1)%w;split.
- refine(Yi8m _ _ _ _ _(dec_clock xq)yq rq iv _ _ Li Ev Rr);[discriminate|vm_compute;reflexivity].
- rewrite wadd by(change(w2n(n2w 1:word 64))with 1;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1:word 64))with 1;lia. }
destruct(YcXn _ _ _ Inv _ _ I0 Step Rw)as[(-> & _)|(xq & wq & (Lt & Ln' & iv & Li & Le) & G & Nz & Rp)];[notsite Here|].
pose proof(Yf4z xq iv nt wq Li Ln' G Nz Le)as Lt'.
destruct(Ynb _ _ _ _ _ _ _ _ Rp)as[(-> & _)|(bq & lsq & rtq & vq & zq & Enq & Eq & _ & R1)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Rl|(wq2 & _ & Rq2)]];[notsite Here| |apply YLq in Rq2;[rewrite Rq2 in Here;notsite Here|intros rl0 wl0 Ll0;inversion Ll0]].
apply YGB in Rl;destruct Rl as(-> & ->);cbn[YJ]in Here;destruct Here as[_ <-].
intros va o A.
set(s1:=set_var _ _ _)in A.
assert(Lt1:FLOOKUP(locals s1)(strlit "topics")=Some(ValWord tp))by(unfold s1;rewrite Ylx by discriminate;exact Lt).
assert(Li1:FLOOKUP(locals s1)(strlit "i")=Some(ValWord iv))by(unfold s1;rewrite Ylx by discriminate;exact Li).
cbn[extra.OPT_MMAP]in A;destruct(eval s1(Var Local(strlit "t")));[|discriminate A].
destruct(eval s1(Op asm.Add _))as[ov|]eqn:Ao;[|discriminate A];injection A as _ ->.
destruct(YHu _ _ _ _ Ao)as(a1 & b1' & A1 & B1 & Ed);injection Ed as ->.
cbn[eval]in A1;rewrite Lt1 in A1;injection A1 as <-.
rewrite(Ya6u s1 _ iv Li1)in B1;injection B1 as <-.
change scratchStart with 2952790016 in *.
rewrite wadd by(rewrite wmul32 by lia;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 by lia;lia.
Qed.


 
End Qr8.

Module QnU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YjqU {F} key d p(s:state 64 F)q u:code s=Yi ->call_global_check key(preserves_key key d)p=true ->lchild p s q u ->
call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C A L;destruct L;cbn[call_global_check]in A;repeat rewrite andb_true_iff in A.
- split;[exact A|reflexivity].
- split;[tauto|reflexivity].
- split;[tauto|exact(YbD key _(Ybw key d)p(proj1 A)s u None C H)].
- split;[destruct(negb _);tauto|reflexivity].
- split;[exact A|reflexivity].
- split;[cbn[call_global_check];exact A|exact(YbD key _(Ybw key d)p A(dec_clock s)u r C H2)].
- destruct dst as[[[|]nm]|];cbn[call_global_check]in A;try discriminate A;apply andb_true_iff in A as[Pf Ah];
(split;[exact Ah|]);destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals];
exact(Ybw key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
- destruct A as[Pf Aq];split;[exact Aq|];destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals].
exact(Ybw key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma YbJU {F} key d root(e:state 64 F)q u:code e=Yi ->call_global_check key(preserves_key key d)root=true ->
lreach root e q u ->FLOOKUP(globals u)key=FLOOKUP(globals e)key.
Proof.
intros C A R;enough(H:call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals e)key)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(YjqU key d p s q u(YcV _ _ _ _ C R)Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
 
Section PTracker.
Variable tgt:funname.
Variable pos:nat.
Definition YdLX(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt)then match nth_error args pos with Some(Var Local x)=>cmem x 32 env |_=>false end else true.
Fixpoint pb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>pb env a && pb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>pb env a && pb env b
| While _ b=>pb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>pb(ck(neqv y)env)b
| DecCall y _ f args b=>YdLX env f args && pb(cbdc y f args env)b
| panLang.Call o f args=>YdLX env f args && match o with Some(_,Some(_,(key,h)))=>pb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YkjC env p(s:state 64 F)q u:lreach b e p s ->pb env p=true ->cb_ok env s ->lchild p s q u ->
exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros At A O L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[pb]in A;repeat rewrite andb_true_iff in A.
- exists(ck(neqv x)env);split;[exact A|apply(YchL s _ env _ O);intros k K;apply YgK;exact(Yru x k K)].
- exists env;split;[tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[tauto|apply(YchL s u env _ O)].
intros k K;exact(YeV k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[exact A|apply(YchL s _ env _ O);intros k K;reflexivity].
- exists(ck(fun k=>keeps_local k p)env);split;[cbn[pb];rewrite YaM1;exact A|].
apply(YchL s u env _ O);intros k K.
rewrite(YeV k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(ck(neqv key)env);split;[exact A|apply(YchL s _ env _ O)].
intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
- destruct A as(_ & A);exists(cbdc key f args env);split;[exact A|].
assert(Keep:cb_ok(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YchL s _ env _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct a0;try exact Keep.
assert(Ar':extra.OPT_MMAP(eval s)[Const w]=Some[ValWord w])by reflexivity.
destruct(Yauw s u _ body ls rt w val Cs H Ar'(HA key sh _ q s At)H0)as(pp & -> & Bd).
intros x0 c0[Eq|I].
+ injection Eq as <- <-;exists pp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Bd].
+ exact(Keep x0 c0 I).
Qed.
Theorem YkjB env q(u:state 64 F):pb env b=true ->cb_ok env e ->lreach b e q u ->exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(YkjC env' p s q u R A' O' L).
Qed.
Corollary YgHH q(u:state 64 F)args:pb[]b=true ->lreach b e q u ->YJ q tgt args ->
forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs pos=Some(ValWord o) ->w2n o+32<=scratchStart.
Proof.
intros A R Here vs o Ev Nv;destruct(YkjB[]q u A(fun x c I=>match I with end)R)as(env & Aq & O).
assert(S:YdLX env tgt args=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[pb]in Aq;apply andb_true_iff in Aq;tauto. }
unfold YdLX in S;rewrite(proj2(bool_decide_spec _)eq_refl)in S.
destruct(nth_error args pos)as[ex|]eqn:Na;[|discriminate S];destruct ex;try discriminate S;destruct v;try discriminate S.
unfold cmem in S;apply existsb_exists in S as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x'.
destruct(O _ _ I)as(p & Lx & Bd).
assert(Ex:forall xs ys,extra.OPT_MMAP(eval u)xs=Some ys ->forall k ex y,nth_error xs k=Some ex ->nth_error ys k=Some y ->eval u ex=Some y).
{ induction xs as[|x0 xs IH];intros ys M k ex y N1 N2;[destruct k;discriminate N1|].
cbn[extra.OPT_MMAP]in M;destruct(eval u x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP(eval u)xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N1,N2;[injection N1 as <-;injection N2 as <-;exact E0|exact(IH ys' eq_refl k ex y N1 N2)]. }
pose proof(Ex args vs Ev pos _ _ Na Nv)as Eo;cbn[eval]in Eo;rewrite Lx in Eo;injection Eo as ->;lia.
Qed.
End PTracker.


 






 
End QnU.

Module QdP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma seq_none {F} p q(s w:state 64 F):evaluate(Seq p q,s)=(None,w) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[injection E as E _;discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma YIl {F} k ex(s w:state 64 F):evaluate(Assign Local k ex,s)=(None,w) ->exists v,eval s ex=Some v /\w=set_var k v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Lemma Yano {F} g p(s w:state 64 F):evaluate(If g p panLang.Skip,s)=(None,w) ->
exists gv,eval s g=Some(ValWord gv) /\((gv<>n2w 0 /\evaluate(p,s)=(None,w)) \/(gv=n2w 0 /\w=s)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[gv]| |]|];try discriminate E;exists gv;split;[reflexivity|].
destruct(bool_decide(gv=n2w 0))eqn:Bd;cbn[negb]in E.
- right;apply bool_decide_spec in Bd;split;[exact Bd|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity].
- left;split;[intro Z;rewrite(proj2(bool_decide_spec _)Z)in Bd;discriminate Bd|exact E].
Qed.
Lemma cmp_eval {F}(s:state 64 F)c x y(a b:word 64):FLOOKUP(locals s)x=Some(ValWord a) ->FLOOKUP(locals s)y=Some(ValWord b) ->
eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord(if asm.word_cmp c a b then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma YbEi(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g<>n2w 0 ->asm.word_cmp c a b=true.
Proof. destruct(asm.word_cmp c a b);[reflexivity|intros <- N;contradiction N;reflexivity]. Qed.
Lemma YbWj(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g=n2w 0 ->asm.word_cmp c a b=false.
Proof. destruct(asm.word_cmp c a b);[intros <- Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma Ysw {F}(s:state 64 F)k v x:k<>x ->FLOOKUP(locals(set_var k v s))x=FLOOKUP(locals s)x.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma Yni {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma op_word {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(EVERY _ _);[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[|discriminate];intro E;injection E as <-;exists w;reflexivity.
Qed.
Lemma YdFV {F}(u z:state 64 F)args p ls rt o a:code u=Yi ->entry_call u(strlit "memcpy")args p ls rt ->
YaaK u args a ->evaluate(p,set_locals ls(dec_clock u))=(o,z) ->memory z a=memory u a.
Proof.
intros Cu En Av Run.
exact(YgH p(set_locals ls(dec_clock u))a Cu(YaPp u args p ls rt a Cu En Av)(p,set_locals ls(dec_clock u))(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _ Cu En)o z Run).
Qed.
 


 
Fixpoint nobind(k:varname)(p:prog 64):bool:=match p with
| Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(k=x)) && nobind k b
| While _ b=>nobind k b
| Seq a b|If _ a b=>nobind k a && nobind k b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>nobind k h
| _=>true end.
Lemma Ygj6 {F} k p(s:state 64 F)q u:keeps_local k p && nobind k p=true ->lchild p s q u ->
keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A L;destruct L;cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A.
- split;[apply andb_true_iff;tauto|apply YgK;intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|exact(YeV k(p,s)(proj1(proj1 A))None u H(or_introl eq_refl))].
- split;[destruct(negb _);apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[cbn[keeps_local nobind];apply andb_true_iff;tauto|].
exact(YeV k(p,dec_clock s)(proj1 A)r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity)).
- destruct dst as[[[|]nm]|];cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A;
(split;[apply andb_true_iff;tauto|]);rewrite YgK;try reflexivity;
intro Q;subst;decompose[and]A;
match goal with H:negb(bool_decide(@eq _ ?x0 ?x0))=true |- _=>rewrite bool_decide_eq_true_2 in H by reflexivity;discriminate H end.
- split;[apply andb_true_iff;tauto|].
rewrite YgK;[reflexivity|intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
Qed.
Lemma YiQ {F} k root(e:state 64 F)q u:keeps_local k root && nobind k root=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros A R;enough(H:keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals e)k)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(Ygj6 k p s q u Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
 
Fixpoint allcalls(f:funname)(p:prog 64):list(list(exp 64)):=match p with
| Dec _ _ _ b|While _ b=>allcalls f b
| Seq a b|If _ a b=>allcalls f a++allcalls f b
| DecCall _ _ g args b=>(if bool_decide(g=f)then[args]else[])++allcalls f b
| panLang.Call k g args=>(if bool_decide(g=f)then[args]else[])++match k with Some(_,Some(_,(_,h)))=>allcalls f h |_=>[]end
| _=>[]end.
Lemma YhAs {F} f p(s:state 64 F)q u:lchild p s q u ->forall x,In x(allcalls f q) ->In x(allcalls f p).
Proof.
destruct 1;intros y I;cbn[allcalls];rewrite ?in_app_iff;auto.
destruct(negb _);auto.
Qed.
Lemma Yfo {F} f root(e:state 64 F)q u args:lreach root e q u ->YJ q f args ->In args(allcalls f root).
Proof.
intros R Here;enough(H:forall x,In x(allcalls f q) ->In x(allcalls f root)).
{ apply H;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[allcalls];
rewrite bool_decide_eq_true_2 by reflexivity;apply in_or_app;left;left;reflexivity. }
clear Here;induction R as[|p s q u R IH L];[auto|intros x I;exact(IH x(YhAs f p s q u L x I))].
Qed.
Lemma mmap_nth {A B}(f:A->option B)xs ys k x:extra.OPT_MMAP f xs=Some ys ->nth_error xs k=Some x ->exists y,nth_error ys k=Some y /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;[destruct k;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists y0;auto|exact(IH ys' k eq_refl N)].
Qed.
 




Lemma Yg7A {F} f root(e u:state 64 F)q args k ex vs y:lreach root e q u ->YJ q f args ->
map(fun a=>nth_error a k)(allcalls f root)=[Some ex] ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs k=Some y ->eval u ex=Some y.
Proof.
intros R Here M Av Nv;pose proof(Yfo f root e q u args R Here)as I.
apply in_map with(f:=fun a=>nth_error a k)in I;rewrite M in I;destruct I as[Nk|[]].
destruct(mmap_nth _ _ _ k ex Av(eq_sym Nk))as(y' & Ny & Ey);rewrite Nv in Ny;injection Ny as <-;exact Ey.
Qed.
 
End QdP.

Module Qb2d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE QoA QoO Qna.

Import Parameters.
Import QfI Qci Qbu QBh Qab.
Import Qbd9.
Import QZ Qaa.

Import QcA.
Import QdlW Qch QaU Qax Qaqg QG Qao.
Import Qayf Qmf Qjs Qcw QgM QdP.
Import QaCx QlP Qe5 Qpt QaCZ Qfx Qm2 Qaw.
 


Definition k_dec:=match Yj0 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YbVV:=match k_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YbZo:=match YbVV with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Ycap:=match YbZo with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Yg1Z:=match Ycap with Seq a _=>a|_=>panLang.Skip end.
Definition pop_tail:=match Y5w with Seq _ b=>b|_=>panLang.Skip end.


Lemma Yk1g:Ycap=Seq Yg1Z Y6V. Proof. reflexivity. Qed.
Lemma YiPg:YbZo=Dec(strlit "found")One(panLang.Const(n2w 0))Ycap. Proof. reflexivity. Qed.
Lemma Yh01:YbVV=Dec(strlit "child")One(panLang.Const(n2w 0))YbZo. Proof. reflexivity. Qed.


Definition mP(p:prog 64):bool:=match p with Seq a _=>YhUv a|_=>false end.
Definition mW(p:prog 64):bool:=match p with If _ _ b=>mP b|_=>false end.
Definition mS(p:prog 64):bool:=match p with Seq _ b=>mW b|_=>false end.
Definition isDec(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with Dec k _ _ b=>bool_decide(k=strlit n) && m b|_=>false end.
Definition mF:=isDec "found" mS.
Definition mCh:=isDec "child" mF.
Definition mK:=isDec "k" mCh.
Definition YBA(m pm:prog 64->bool):Prop:=forallb(YqF m(fun _=>false))(functions guestAst)=true /\
forallb(YaE(YhI m pm)(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI m pm)(fun _=>true)QG.entry_call=true /\m QG.entry_call=false.




Lemma YaMn {F} m pm(start s:state 64 F)q:YBA m pm ->code start=Yi ->
reached QG.entry_call start q s ->m q=true ->
exists p x,reached QG.entry_call start p x /\child_run p x q s /\pm p=true.
Proof.
intros(Dc & Pa & Ex & Rm)C At M.
destruct(Ygb m pm(fun _=>false)Dc Pa QG.entry_call start s q C Ex Rm At M)
as(p & x & Rp & Ed & [Ok|(f & args & ls & rt & Bad & _)]);[exists p,x;auto|discriminate Bad].
Qed.
Lemma pin {F} m(start x:state 64 F)p t:code start=Yi ->YeS m QG.entry_call=[t] ->
reached QG.entry_call start p x ->m p=true ->p=t.
Proof. intros C G R M;pose proof(Yc9 m QG.entry_call start x p C R M)as I;rewrite G in I;destruct I as[<-|[]];reflexivity. Qed.




 
End Qb2d.

Module QbyU.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qbtl Qag7.
Import QlP.
Definition Yg2E:=YgwC Y9t(YglT Yj0 YbGG YaKK)guestFn__node_rlp_fill.
Definition YdVB:=Eval vm_compute in match Yg2E with Some n=>n|None=>0 end.
Lemma Yk3M:Yg2E=Some YdVB.
Proof. vm_compute;reflexivity. Qed.


Lemma Yk3O {F} root(start:state 64 F):YbkH root start ->
Ycj root start(Yh guestFn__node_rlp_fill)YdVB.
Proof.
intro Size;refine(Y6m root start _ _(YcEf root start)_ _ _ Yk3M).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;injection P as <-;exact(Yk4e root start Size).
Qed.
Definition Yk4g:=fold_left YNJ YbAr(Y9t
|+ (strlit "_mpt_insert_node",YesJ) |+ (strlit "_mpt_delete_node_body",YdKq)
|+ (strlit "_node_rlp_fill",YdVB)).
Definition Yk4b:=Eval vm_compute in match YaZ Yk4g(strlit "mpt_root")with Some n=>n|None=>0 end.
End QbyU.

Module QcVz.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QU QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import Qbtl.
Import QbyU.
Definition Yk4a:=YaVE YiIS Yk4b YaHq.
Definition Yk39:=Eval vm_compute in match Yk4a with Some n=>n|None=>0 end.
End QcVz.

Module QdlX.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QU QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import QlP QbyU QcVz.
Import QNf.
Section MappedInverseCertificate.
Variable rollback:prog 64->state 64 HostMemory->Prop.
Hypothesis priced:forall root start,rollback root start ->Ycj root start(Yh guestFn_htab_truncate)(8+YabR(2^64)).




Local Opaque YbQr YcKQ Yk39 Ya3h YaVE Y4F Yav4 YcKO.




End MappedInverseCertificate.
End QdlX.

Module QbJg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QaF2 Qaqg QaA0 Qaw.
Import Qayf.









Lemma Ydei {F} (s t:state 64 F):
child_run(While YjV Yj0)s(While YjV Yj0)t ->
YapC YjV s /\clock s<>0 /\evaluate(Yj0,dec_clock s)=(None,t).
Proof.
intro Edge;inversion Edge;subst;try discriminate.
destruct H6 as[->| ->].
- split;[eexists;split;eassumption|auto].
- exfalso;eapply(Yb9P Yj0 eq_refl F);eassumption.
Qed.
End QbJg.

Module QdlY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import QaM.
Import Qp9 Qoh.
Fixpoint has_walk_tail(p:prog 64):bool:=YaW1 p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_walk_tail b
|Seq a b|If _ a b=>has_walk_tail a || has_walk_tail b
|_=>false end.
Fixpoint walk_spine(p:prog 64):bool:=match p with
|Dec _ _ _ b=>walk_spine b
|DecCall _ _ _ _ b=>(negb(YaW1 p) || negb(has_walk_tail b)) && walk_spine b
|Seq a b=>negb(has_walk_tail a) && ((negb(YaW1 p) || negb(has_walk_tail b)) && walk_spine b)
|If _ a b=>negb(has_walk_tail a || has_walk_tail b)
|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_walk_tail b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d))in(negb(has_walk_tail p) || bool_decide(fst d=strlit "_node_rlp_fill")) && walk_spine p.
Example guest_walk_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma all_spines f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) ->
(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) && walk_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) && walk_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_walk_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YlI3 {F} (u:state 64 F)p s:caller_path YaW1 YKD u p s ->has_walk_tail p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_walk_tail];rewrite H;cbn;try assumption.
all:apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YfhI {F} (post:state 64 F->Prop)p s:=forall u,caller_path YaW1 YKD u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_walk_tail p=false ->YfhI post p s.
Proof. intros Missing u P;pose proof(YlI3 u p s P);congruence. Qed.
Lemma Yh2C p:has_walk_tail p=false ->walk_spine p=true.
Proof.
induction p;cbn[has_walk_tail walk_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as[o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End QdlY.

Module QbyV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import QaM.
Import Qp9 Qoh QdlY QaEq QlP Qaw.
Local Opaque Yi.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->
YfhI post(Yh guestFn__node_rlp_fill)st.
Definition spine_fact p s:=walk_spine p=true /\YfhI post p s.
Lemma off_spine p s:has_walk_tail p=false ->spine_fact p s.
Proof. intro H;exact(conj(Yh2C p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs & _ & L & _)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_walk_tail p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite YbXj in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yi ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YN _ _ C _ _ R)as Code;destruct H;cbn[walk_spine]in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as[_ Rest];apply andb_true_iff in Rest as[Safe S].
destruct(YaW1(Seq p q))eqn:Mark.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;eassumption].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn[has_walk_tail YaW1];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as[Safe S];destruct(YaW1(DecCall key sh f args q))eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
Theorem YhED s:code start=Yi ->reached QG.entry_call start YKD s ->post s.
Proof. intros C Site;exact(proj2(every_spine_post _ _ C Site)s(at_mark YaW1 YKD s eq_refl)). Qed.
End Transfers.

Import Qab.
Theorem YeBE {F} (start s:state 64 F): mapped start ->
(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->
Y7 st) ->
reached QG.entry_call start YKD s ->Y7 s /\exists q,YmP s q[q].
Proof.
intros M Sites Visit;eapply(YhED(fun st=>Y7 st /\exists q,YmP st q[q])start);[|exact(proj1 M)|exact Visit].
intros st R dest Path;destruct(YiMG st dest(path_mapped _ _ _ _ M R) (Sites _ R)Path)as(A & q & node & Stack & _);split;[exact A|exists q;exact Stack].
Qed.
End QbyV.

Module Qb2e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import QaM.
Import Qp9 Qoh.
Import QbJg QbyV.
Definition Ybui(p:prog 64):=match p with
|While _(Dec k _ _ _)=>bool_decide(k=strlit "nd")|_=>false end.
Definition YbVN p child(below:list(prog 64)):=
if Ybui child then p::below else below.
Fixpoint walk_parents(p:prog 64):list(prog 64):=match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>YbVN p b(walk_parents b)
|Seq a b|If _ a b=>YbVN p a(walk_parents a)++YbVN p b(walk_parents b)
|_=>[]end.
Definition YgBu(d:funname*(list(varname*shape)*(prog 64*shape))):=walk_parents(fst(snd(snd d))).
Definition YlF6(d:funname*(list(varname*shape)*(prog 64*shape))):=negb(Ybui(fst(snd(snd d)))).
Example guest_walk_parents:flat_map YgBu(functions guestAst)=[YKD].
Proof. vm_compute;reflexivity. Qed.
Example walk_is_never_function_body:forallb YlF6(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbSb p:=forall q,In q(walk_parents p) ->q=YKD.
Local Transparent Yi.
Lemma YhUa f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) ->
YbSb b /\Ybui b=false.
Proof.
change Yi with(FUPDATE_LIST FEMPTY(functions guestAst)).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;split.
- intros q InQ;assert(Found:In q(flat_map YgBu(functions guestAst)))by
(apply in_flat_map;exists(f,(ps,(b,rt)));split;assumption).
rewrite guest_walk_parents in Found;destruct Found as[Eq|[]];symmetry;exact Eq.
- pose proof walk_is_never_function_body as OK;rewrite forallb_forall in OK;apply Bool.negb_true_iff;exact(OK _ L).
Qed.
Local Opaque Yi.
Definition Yep8(p:prog 64) (children:list(prog 64)):=forall q,In q children ->q=YKD.
Lemma YcZz p b:Yep8 p(YbVN p b(walk_parents b)) ->
YbSb b /\(Ybui b=true ->p=YKD).
Proof.
unfold Yep8,YbVN;destruct(Ybui b);intros H;split;try discriminate;
[intros q K;apply H;right;exact K|intros;apply H;left;reflexivity|exact H].
Qed.
Lemma YffS p a b:Yep8 p(YbVN p a(walk_parents a)++YbVN p b(walk_parents b)) ->
(YbSb a /\(Ybui a=true ->p=YKD)) /\
(YbSb b /\(Ybui b=true ->p=YKD)).
Proof. intro H;split;apply YcZz;intros q K;apply H;apply in_or_app;auto. Qed.
End Qb2e.

Module Qbjt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Lemma YgBp {F} (s:state 64 F)name args b ls rt:code s=Yi ->
QJ.entry_call s name args b ls rt ->YbSb b /\Ybui b=false.
Proof.
intros C(vs & Args & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi name)as[[ps[p sh]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate];eapply YhUa;exact D.
Qed.
Lemma Ygj3 {F} (s t:state 64 F)p q:code s=Yi ->YbSb p ->
child_run p s q t -> YbSb q /\(Ybui q=true -> p=YKD \/p=q).
Proof.
intros C P Edge;destruct Edge.
- destruct(YcZz _ _ P);auto.
- destruct(YffS _ _ _ P)as[[V Parent]_];auto.
- destruct(YffS _ _ _ P)as[_[V Parent]];auto.
- destruct(YffS _ _ _ P)as[[V1 Parent1] [V2 Parent2]];destruct(negb _);auto.
- destruct(YgBp _ _ _ _ _ _ C H)as[V N];split;[exact V|congruence].
- destruct(YgBp _ _ _ _ _ _ C H)as[V N];split;[exact V|congruence].
- destruct(YcZz _ _ P);auto.
- auto.
- destruct(YcZz _ _ P);auto.
- destruct(YcZz _ _ P);auto.
Qed.
Lemma YktX {F} (start s:state 64 F)p:code start=Yi ->
reached QG.entry_call start p s ->YbSb p.
Proof.
intros C Site;induction Site;[intros q[]|].
exact(proj1(Ygj3 _ _ _ _(YN _ _ C _ _ Site)IHSite H)).
Qed.
Import Qab Qm1.
Definition Yf6H {F} (s:state 64 F):=Y7 s /\exists sp frames,YmP s sp frames.
Definition Ydu7 {F} (start:state 64 F):=
forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y7 st.

Lemma Yjg6 {F} (start s u:state 64 F)p:mapped start ->Ydu7 start ->
p<>While YjV Yj0 ->reached QG.entry_call start p s ->
child_run p s(While YjV Yj0)u ->Yf6H u.
Proof.
intros Map Install Different Site Edge;pose proof(proj1 Map)as C.
destruct(Ygj3 _ _ _ _(YN _ _ C _ _ Site) (YktX _ _ _ C Site)Edge)
as[_ Parent];destruct(Parent eq_refl)as[->|Eq];[|contradiction].
assert(Eq:u=s)by(inversion Edge;reflexivity).
subst u;destruct(YeBE start s Map Install Site)as(A & q & Stack);split;[exact A|exists q,[q];exact Stack].
Qed.
Lemma Ygyr {F} root(start s t:state 64 F)sp frames:
reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->
YmP s sp frames ->YapC YjV s ->clock s<>0 ->
Ya7p root start ->evaluate(Yj0,dec_clock s)=(None,t) ->
exists next after,YmP t next after /\YbMI sp next frames after.
Proof.
intros Here Map Arena Stack(w & G & On)Clock Protect Run;destruct frames as[|q rest].
- destruct Stack as(_ & _ & Top & _).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top.
cbn[YjV Yyv eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as <-;contradiction.
- assert(Body:reached root start Yj0(dec_clock s))by(eapply reached_child;[exact Here|eapply while_body_run;eassumption]).
exact(Yj0S root start(dec_clock s)t sp q rest Body(proj1 Map)Arena Stack Protect Run).
Qed.
Theorem YfUY {F} (start s:state 64 F):mapped start ->Ydu7 start ->
Ya7p QG.entry_call start ->reached QG.entry_call start(While YjV Yj0)s ->Yf6H s.
Proof.
intros M Init Protect Site;remember(While YjV Yj0)as walk eqn:Target in Site.
induction Site as[|p s prog u Prev IH Edge];[discriminate|].
destruct(classical_dec(p=While YjV Yj0))as[Same|Other];subst prog.
2:{ exact(Yjg6 start s u p M Init Other Prev Edge). }
subst p;destruct(Ydei s u Edge)as(On & Clock & Run).
destruct(IH eq_refl)as(A & sp & frames & Stack).
pose proof(path_mapped _ _ _ _ M Prev)as Map.
destruct(Ygyr _ _ _ _ _ _ Prev Map A Stack On Clock Protect Run)as(next & after & New & _).
split;[exact(YbSj(dec_clock s)u None Map A Run Logic.I)|exists next,after;exact New].
Qed.
Theorem YdBm {F} (start:state 64 F):mapped start ->Ydu7 start ->
Ya7p QG.entry_call start ->YbkH QG.entry_call start.
Proof.
intros M Init Protect;split.
- intros s Visit _;exact(proj2(YfUY start s M Init Protect Visit)).
- intros s t sp frames Visit Map Stack On Clock Run _.
exact(Ygyr _ _ _ _ _ _ Visit Map(proj1(YfUY start s M Init Protect Visit))Stack On Clock Protect Run).
Qed.
End Qbjt.

Module QaYC.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QU QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import QlP QbyU QcVz.
Import QNf.
Import QdlX Qbjt Qayf Qaj.
Import QaF1 QaTz Qa7U Qab Qaqg QaC.
Definition Ya6h {F} root(start:state 64 F):=
forall u sp fr rest,reached root start Y6V u ->YmP u sp(fr::rest) ->
forall t,evaluate(YGn,u)=(None,t) ->exists node,Ya u(strlit "nd")node /\
(YbY4 u fr node \/YcQl u fr node \/YbY2 u fr node).
Theorem YdF0 {F} root(start:state 64 F):
mapped start ->Ya6h root start ->Ya7p root start.
Proof.
intros M Sites u sp fr rest At P t Call.
destruct(Sites _ _ _ _ At P _ Call)as(node & Nd & [Leaf|[Ext|Branch]]);
[apply(Yjrp u t sp fr rest node)|apply(YiHC u t sp fr rest node)|apply(YhO2 u t sp fr rest node)];
try assumption;exact(path_mapped _ _ _ _ M At).
Qed.
End QaYC.

Module Qb8Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE QoA QoO Qna.

Import Parameters.
Import QfI Qci Qbu QBh Qab.
Import Qbd9.
Import QZ Qaa.

Import QcA.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import QaLE Qad QaGR QaC Qn6 QaF2.
Import Qb2d QboQ Qa6D QaJG QaBh QaIh Qa6C QaS0 QbqR QL0 Qak5 QbY QhB QaA0 QaYC QnY QlP Qaw Qfx Qe5 QaHh QcJ QwB Qcw QQ.
Import Qa2 ProtectedGlobal Qag Qdt Qm1 QbJg Qlp.
Import Qch QaU Qax Qaqg QG Qao Qayf Qjs QJ.
 
Definition loop_inv {F}(s:state 64 F)h live kinds:=mapped s /\Y7 s /\
YbY s Yc3 Yc2 YF /\
exists sp frames hp,YmP s sp frames /\YdT s h hp live kinds /\Ymw s h live kinds /\
Yagc s frames hp live kinds.
Definition Y6W:prog 64:=While YjV Yj0.
Definition YdHh:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 8)]).
Definition k_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 0)]).
Lemma YlIY:Yj0=Dec(strlit "nd")One YdHh k_dec. Proof. reflexivity. Qed.
Lemma k_eq2:k_dec=Dec(strlit "k")One k_read YbVV. Proof. reflexivity. Qed.
Lemma Yk1U:Yg1Z=Ywk. Proof. reflexivity. Qed.
Definition mR:=isDec "nd" mK.
Definition mL(p:prog 64):bool:=match p with While _ b=>mR b|_=>false end.
Local Example back_checks2:YBA mW mS /\YBA mS mF /\YBA mF mCh /\YBA mCh mK /\YBA mK mR /\YBA mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeS mS QG.entry_call=[Ycap] /\YeS mF QG.entry_call=[YbZo] /\
YeS mCh QG.entry_call=[YbVV] /\YeS mK QG.entry_call=[k_dec] /\
YeS mR QG.entry_call=[Yj0] /\YeS mL QG.entry_call=[Y6W].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).


Theorem YhYk {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->
eval(dec_clock w)YdHh=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(Ywk,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,YmP u sp(fr::rest) ->exists node,Ya u(strlit "nd")node /\YN2 u fr node.
Proof.
intros(M & Ar & Lay & sp0 & frames0 & hp & Pk & Pool & Typed & Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_ & _ & Top & _);cbn[YDu]in Top.
pose proof Pu as(_ & _ & Tu & Lu);cbn[YDu]in Tu;destruct Lu as(_ & Nz & _).
assert(Keep:FLOOKUP(locals u)YbF=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbF)
by exact(YeV YbF(Ywk,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbF in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr & Room & n & i & Inn & Bi & Ncell & Cur & Data) & Wait).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof Pk as(G & Low & Top & Links);cbn[YDu]in Top.
assert(Top0:Ya(dec_clock w)YbF fr0)by exact Top.
pose proof(YK5 _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YnA(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YnA(kinds n)))by(apply(YK5 _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YnA(kinds n))))in Scan.
assert(K:Ya en YbF fr0 /\Ya en(strlit "nd")n /\Ya en(strlit "k")(YnA(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Me:mapped en)by exact M.
assert(Pack:YmP en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' & fp & sp' & (H' & Fp & Sp') & Ord).
rewrite Hp in H';injection H' as <-;rewrite G in Sp';injection Sp' as <-.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(Yg1I en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du & _).
destruct(Ye4W en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su & Pu' & Tu & _).
destruct(YdVq en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au & Lu & _ & _).
pose proof Pu as(_ & _ & Tf & _);pose proof Su as(_ & _ & Tf0 & _);cbn[YDu]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YP _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeV(strlit "nd")(Ywk,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(YgU1 u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
 


Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)Yj0=true /\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)Yj0=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem Yjzh {F}(w u:state 64 F)h live kinds:loop_inv w h live kinds ->
child_run Y6W w Y6W u ->loop_inv u h live kinds.
Proof.
intros(M & Ar & Lay & sp & frames & hp & Pk & Pool & Typed & Frames)Edge.
destruct(Ydei w u Edge)as(_ & _ & Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(Ydei w u Edge)as((g & Eg & Ng) & _ & _);pose proof Pk as(_ & _ & Top & _);cbn[YDu]in Top.
unfold YjV,Yyv in Eg;cbn[eval]in Eg;unfold Ya,YbF in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as <-;apply Ng;reflexivity. }
destruct(Yf9n(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)
as(frames' & ptr & next & Pk' & Pool' & Typed' & Frames' & _).
destruct walk_sponge as(Cs & Cp).
split;[exact(YP _ _ _ _ Run Md)|split;[exact(YbSj(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold YbY in *;
rewrite(YbD _ _(Ybw(strlit "keccak_st")8)Yj0 Cs(dec_clock w)u _(proj1 Md)Run),
(YbD _ _(Ybw(strlit "keccak_pad")8)Yj0 Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
 
End Qb8Q.

Module QcgN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG.
Import QnY Qp6 QbmV.
Import QbI3 QaBh Qad QwB Qan.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qb8Q Qb2d Qch QaU Qoh QnI QbI3 QbWn QbqP Qm1 QbtA QboP QaSo Qak5 QiM QJ QG Qao Qd9 QbFR QbWo Qbl QaYC.
 
Definition FB:=Yh guestFn__node_rlp_fill.
Definition fr_dec:=match FB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition st0:=match Yak9 with Seq a _=>a|_=>panLang.Skip end.
Definition rb1:=match Yak9 with Seq _ b=>b|_=>panLang.Skip end.
Definition st8:=match rb1 with Seq a _=>a|_=>panLang.Skip end.
Definition rb2:=match rb1 with Seq _ b=>b|_=>panLang.Skip end.
Definition st16:=match rb2 with Seq a _=>a|_=>panLang.Skip end.
Definition rb3:=match rb2 with Seq _ b=>b|_=>panLang.Skip end.
Definition beg:=match rb3 with Seq a _=>a|_=>panLang.Skip end.
Definition YblZ:=match rb3 with Seq _ b=>b|_=>panLang.Skip end.
Definition tail2:=match YKD with Seq _ b=>b|_=>panLang.Skip end.
Lemma fb_eq:FB=DecCall(strlit "mark")One(strlit "scratch_mark")[]fr_dec. Proof. reflexivity. Qed.
Lemma YiRw:fr_dec=DecCall(strlit "fr")One(strlit "scratch_alloc")[panLang.Const(n2w 48)]Yak9. Proof. reflexivity. Qed.
Lemma rb_eq:Yak9=Seq st0 rb1. Proof. reflexivity. Qed.
Lemma rb1_eq:rb1=Seq st8 rb2. Proof. reflexivity. Qed.
Lemma rb2_eq:rb2=Seq st16 rb3. Proof. reflexivity. Qed.
Lemma rb3_eq:rb3=Seq beg YblZ. Proof. reflexivity. Qed.
Lemma top_eq:YblZ=Dec(strlit "top")One(Var Local(strlit "fr"))YKD. Proof. reflexivity. Qed.


Lemma Yg5M:Yats=Seq st0(Seq st8(Seq st16 beg)). Proof. reflexivity. Qed.
Lemma YglS:fill_encoding_loop=Y6W. Proof. reflexivity. Qed.
Definition gLT(p:prog 64):bool:=match p with Seq a _=>mL a|_=>false end.
Definition gTop:=isDec "top" gLT.
Definition gSR(m:prog 64->bool)(p:prog 64):bool:=match p with Seq _ b=>m b|_=>false end.
Definition gR3:=gSR gTop.
Definition gR2:=gSR gR3.
Definition gR1:=gSR gR2.
Definition gR0:=gSR gR1.
Definition gDC(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with DecCall k _ _ _ b=>bool_decide(k=strlit n) && m b|_=>false end.
Definition gFr:=gDC "fr" gR0.
Definition gMk:=gDC "mark" gFr.
Definition sBad(p:prog 64):bool:=match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>mL b|Seq _ b=>mL b|If _ a b=>mL a || mL b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>mL b|_=>false end.
Local Example first_checks:YBA gLT gTop /\YBA gTop gR3 /\YBA gR3 gR2 /\YBA gR2 gR1 /\YBA gR1 gR0 /\
YBA gR0 gFr /\YBA gFr gMk /\forallb(YqF mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeS gLT QG.entry_call=[YKD] /\YeS gTop QG.entry_call=[YblZ] /\
YeS gR3 QG.entry_call=[rb3] /\YeS gR2 QG.entry_call=[rb2] /\YeS gR1 QG.entry_call=[rb1] /\
YeS gR0 QG.entry_call=[Yak9] /\YeS gFr QG.entry_call=[fr_dec] /\YeS gMk QG.entry_call=[FB] /\
YeS sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjMR {F}(s:state 64 F)f args ls rt:code s=Yi ->QJ.entry_call s f args Y6W ls rt ->False.
Proof.
intros C En;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL).
pose proof(Yakc mL(fun _=>false)DcL s f args Y6W ls rt C En eq_refl)as Bad;discriminate Bad.
Qed.
 
Lemma Yarb {F}(start s u:state 64 F)p:code start=Yi ->p<>Y6W ->
reached QG.entry_call start p s ->child_run p s Y6W u ->p=YKD /\u=s.
Proof.
intros C Other Rp Edge;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL);destruct first_sites as(S1 & _ & _ & _ & _ & _ & _ & _ & SB).
inversion Edge;subst.
all:try solve[exfalso;pose proof(Yc9 sBad _ _ _ _ C Rp ltac:(vm_compute;reflexivity))as I;rewrite SB in I;exact I].
all:try solve[exfalso;match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yakc mL(fun _=>false)DcL _ _ _ _ _ _(YN _ _ C _ _ Rp)En ltac:(vm_compute;reflexivity))as Bad;discriminate Bad end].
all:try solve[exfalso;apply Other;assumption].
all:try solve[split;[exact(pin _ _ _ _ _ C S1 Rp ltac:(vm_compute;reflexivity))|reflexivity]].
all:try solve[exfalso;match goal with H:(if ?c then _ else _)=Y6W |- _=>destruct c;subst end;
pose proof(Yc9 sBad _ _ _ _ C Rp ltac:(cbn[sBad];apply Bool.orb_true_iff;first[left;vm_compute;reflexivity|right;vm_compute;reflexivity]))as I;
rewrite SB in I;exact I].
all:try solve[exfalso;apply Other;reflexivity].
all:exfalso;match goal with Rx:reached _ _ _ ?x,En:QJ.entry_call ?x _ _ _ _ _ |- _=>exact(YjMR _ _ _ _ _(Qaf.YN _ _ C _ _ Rx)En)end.
Qed.




 
End QcgN.

Module QbbY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG.
Import QnY Qp6 QbmV.
Import QbI3 QaBh Qad QwB Qan.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qch QaU Qoh QnI QbI3 QbWn QbqP Qm1 QbtA QboP QaSo Qak5 QiM QJ QG Qao Qd9 QbFR QbWo Qbl QaYC.
Import QaA0 Qb2d Qb8Q QcgN.
Local Example first_checks:YBA gLT gTop /\YBA gTop gR3 /\YBA gR3 gR2 /\YBA gR2 gR1 /\YBA gR1 gR0 /\
YBA gR0 gFr /\YBA gFr gMk /\forallb(YqF mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeS gLT QG.entry_call=[YKD] /\YeS gTop QG.entry_call=[YblZ] /\
YeS gR3 QG.entry_call=[rb3] /\YeS gR2 QG.entry_call=[rb2] /\YeS gR1 QG.entry_call=[rb1] /\
YeS gR0 QG.entry_call=[Yak9] /\YeS gFr QG.entry_call=[fr_dec] /\YeS gMk QG.entry_call=[FB] /\
YeS sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YBA mW mS /\YBA mS mF /\YBA mF mCh /\YBA mCh mK /\YBA mK mR /\YBA mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeS mS QG.entry_call=[Ycap] /\YeS mF QG.entry_call=[YbZo] /\
YeS mCh QG.entry_call=[YbVV] /\YeS mK QG.entry_call=[k_dec] /\
YeS mR QG.entry_call=[Yj0] /\YeS mL QG.entry_call=[Y6W].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
 
Definition Yhlc {F}(e:state 64 F):=exists h node,mapped e /\Y7 e /\Ya e(strlit "node")node /\
YddD e h node /\YbY e Yc3 Yc2 YF.
Definition YlPw {F}(e:state 64 F):=forall u sp fr rest,reached FB e Y6V u ->YmP u sp(fr::rest) ->
forall t,evaluate(YGn,u)=(None,t) ->exists node,Ya u(strlit "nd")node /\YN2 u fr node.



 
Theorem Yh1E {F}(start u:state 64 F):code start=Yi ->reached QG.entry_call start Y6V u ->
exists w vnd vk,reached QG.entry_call start Y6W w /\eval(dec_clock w)YdHh=Some vnd /\
eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk /\evaluate(Ywk,pre_scan(dec_clock w)vnd vk)=(None,u) /\
(forall r(st:state 64 F),reached r st Y6W w ->reached r st Y6V u).
Proof.
intros C R;destruct back_checks2 as(B3 & B4 & B5 & B6 & B7 & B8);destruct site_checks2 as(S3 & S4 & S5 & S6 & S7 & S8).
destruct(YaMn _ _ start _ _ B3 C R ltac:(vm_compute;reflexivity))as(p3 & x3 & R3 & E3 & M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite Yk1g in E3;inversion E3 as[| |? ? ? ? Scan| | | | | | |];subst.
destruct(YaMn _ _ start _ _ B4 C R3 ltac:(vm_compute;reflexivity))as(p4 & x4 & R4 & E4 & M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite YiPg in E4;inversion E4 as[? ? ? ? ? v4 Ev4 _| | | | | | | | |];subst.
destruct(YaMn _ _ start _ _ B5 C R4 ltac:(vm_compute;reflexivity))as(p5 & x5 & R5 & E5 & M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite Yh01 in E5;inversion E5 as[? ? ? ? ? v5 Ev5 _| | | | | | | | |];subst.
destruct(YaMn _ _ start _ _ B6 C R5 ltac:(vm_compute;reflexivity))as(p6 & x6 & R6 & E6 & M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite k_eq2 in E6;inversion E6 as[? ? ? ? ? vk Ek _| | | | | | | | |];subst.
destruct(YaMn _ _ start _ _ B7 C R6 ltac:(vm_compute;reflexivity))as(p7 & x7 & R7 & E7 & M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YlIY in E7;inversion E7 as[? ? ? ? ? vnd Enw _| | | | | | | | |];subst.
destruct(YaMn _ _ start _ _ B8 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8 & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8 as E8c;unfold Y6W in E8;inversion E8;subst.
cbn[eval]in Ev4,Ev5;injection Ev4 as <-;injection Ev5 as <-.
exists x8,vnd,vk;split;[exact R8|split;[exact Enw|split;[exact Ek|split;[rewrite<-Yk1U;exact Scan|]]]].
intros r st Rw.
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[exact Rw|exact E8c].

Qed.
 




 


 
Definition YiKc {F}(start:state 64 F):=forall e,reached QG.entry_call start FB e ->
mapped e /\Y7 e /\YbY e Yc3 Yc2 YF.
Definition YlEL {F}(e:state 64 F):=exists h node,Ya e(strlit "node")node /\YddD e h node.
End QbbY.

Module QbFY.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf QdP QT QN QJ Qao Qa3 QG.

Definition YefW f(d:funname*(list(varname*shape)*(prog 64*shape))) :=
match allcalls f(fst(snd(snd d)))with[]=>[]|_=>[fst d]end.
Definition YaBu f:=flat_map(YefW f)(functions guestAst).

Lemma YbVq fs g ps b rt f args:
FLOOKUP(FUPDATE_LIST FEMPTY fs)g=Some(ps,(b,rt)) ->In args(allcalls f b) ->In g(flat_map(YefW f)fs).
Proof.
intros D Site;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V.
apply in_flat_map;exists(g,(ps,(b,rt)));split;[exact V|].
unfold YefW;cbn[fst snd];destruct(allcalls f b);[contradiction|now left].
Qed.

Local Opaque guestAst.
Theorem Yd3x {F} root(start caller:state 64 F)q f args g params body result:
code start=Yi ->allcalls f root=[] ->YaBu f=[g] ->
FLOOKUP Yi g=Some(params,(body,result)) ->
reached root start q caller ->YJ q f args ->
exists site before xs ls,reached root start site before /\YJ site g xs /\
QJ.entry_call before g xs body ls result /\lreach body(set_locals ls(dec_clock before))q caller.
Proof.
intros C Init Only Decl At Here.
destruct(YNI _ _ _ _ At)as[Local|(p & s & name & xs & b & ls & rt & Path & Call & Enter & Local)].
{ pose proof(Yfo _ _ _ _ _ _ Local Here)as I;now rewrite Init in I. }
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(YN _ _ C _ _ Path)in L.
destruct(FLOOKUP Yi name)as[[ps[pc sh]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate].
assert(DF:FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))name=Some(ps,(pc,sh)))by exact D.
pose proof(YbVq(functions guestAst)_ _ _ _ _ _ DF(Yfo _ _ _ _ _ _ Local Here))as Member.
change(In name(YaBu f))in Member;rewrite Only in Member;destruct Member as[Eq|[]];subst name;rewrite Decl in D;injection D as <- <- <-.
exists p,s,xs,ls;auto.
Qed.

Example reflected_fill_callers:
YaBu(strlit "_node_rlp_fill")=[strlit "node_rlp"] /\
YaBu(strlit "node_rlp")=[strlit "node_hash"] /\
YaBu(strlit "node_hash")=[strlit "mpt_root"].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation rlp_name:=(strlit "node_rlp").
Local Abbreviation hash_name:=(strlit "node_hash").
Local Abbreviation YdTA:=(strlit "mpt_root").
Local Abbreviation YbY0:=(strlit "_node_rlp_fill").
Example wrapper_decls:
FLOOKUP Yi rlp_name=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yi hash_name=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)) /\
FLOOKUP Yi YdTA=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YiJ3 {F}(start caller:state 64 F)q args:
code start=Yi ->reached QG.entry_call start q caller ->YJ q YbY0 args ->
exists root_entry hash_site hash_caller YcSp hash_locals
Ya8P rlp_caller rlp_args rlp_locals,
reached QG.entry_call start(Yh guestFn_mpt_root)root_entry /\
lreach(Yh guestFn_mpt_root)root_entry hash_site hash_caller /\
YJ hash_site hash_name YcSp /\
QJ.entry_call hash_caller hash_name YcSp(Yh guestFn_node_hash)hash_locals One /\
lreach(Yh guestFn_node_hash)(set_locals hash_locals(dec_clock hash_caller))Ya8P rlp_caller /\
YJ Ya8P rlp_name rlp_args /\
QJ.entry_call rlp_caller rlp_name rlp_args(Yh guestFn_node_rlp)rlp_locals(Comb[One;One]) /\
lreach(Yh guestFn_node_rlp)(set_locals rlp_locals(dec_clock rlp_caller))q caller.
Proof.
intros C At Here;destruct reflected_fill_callers as(R & H & T);destruct wrapper_decls as(DR & DH & DT).
destruct(Yd3x QG.entry_call start caller q YbY0 args _ _ _ _ C eq_refl R DR At Here)
as(r & v & ra & rl & AR & CR & ER & LR).
destruct(Yd3x QG.entry_call start v r rlp_name ra _ _ _ _ C eq_refl H DH AR CR)
as(h & u & ha & hl & AH & CH & EH & LH).
destruct(Yd3x QG.entry_call start u h hash_name ha _ _ _ _ C eq_refl T DT AH CH)
as(p & z & xs & ls & AP & CP & EP & LP).
exists(set_locals ls(dec_clock z)),h,u,ha,hl,r,v,ra,rl.
split;[|auto 8].
refine(reached_child _ _ _ _ _ _ AP _).
destruct p;cbn[YJ]in CP;try contradiction;destruct CP as[-> ->];
first[eapply called_run;exact EP|eapply bound_run;exact EP].
Qed.
End QbFY.

Module QbyW.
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
Import Qa0U Qa74 QN QT QU Qou QcJ Qbs QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeQg {F}(s:state 64 F)e:
eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
exists w,eval s e=Some(ValWord w) /\w<>n2w 0.
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;intros Test.
exists w;split;[reflexivity|intros ->;discriminate Test].
Qed.
Lemma YeQf {F}(s:state 64 F)e:
eval s(Cmp NotEqual e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
eval s e=Some(ValWord(n2w 0)).
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;now subst|discriminate].
Qed.
Theorem Yk5i {F}(s t:state 64 F)child ret:
Ya s(strlit "child")child ->ret<>ValWord(n2w 0) ->
evaluate(Yh guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros Child Non Run.
destruct(Ycvl _ _ _ _ _ Non Run)as(G1 & Rest).
destruct(Ycvl _ _ _ _ _ Non Rest)as(G2 & Last).
destruct(Ycvl _ _ _ _ _ Non Last)as(G3 & _).
destruct(YeQg _ _ G1)as(c & Read & C);change(Ya s(strlit "child")c)in Read.
unfold Ya in Read;rewrite Child in Read;injection Read as <-.
destruct(YeQg _ _ G2)as(tag & Read & NZ).
destruct(YarT _ _ _ Read)as(a & Addr & Dom & Value).
change(eval s(increment(strlit "child")(n2w 0))=Some(ValWord a))in Addr.
rewrite(Ybc s _ _(n2w 0)Child),(proj1 WORD_ADD_0)in Addr;injection Addr as <-.
destruct(YarT _ _ _(YeQf _ _ G3))as(b & B & Bd & Cell).
change(eval s(increment(strlit "child")(n2w 8))=Some(ValWord b))in B.
rewrite(Ybc s _ _(n2w 8)Child)in B;injection B as <-.
split;[exact C|split;[exact Dom|split;[rewrite Value;congruence|auto]]].
Qed.

Theorem YfZU {F}(s t:state 64 F)child found:
code s=Yi ->Ya s(strlit "child")child ->evaluate(Yc75,s)=(None,t) ->
Ya t(strlit "found")found ->found<>n2w 0 ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C Ch Run Fd Non.
destruct(YcW s t(Some(strlit "found"))_ _ Run)
as(pc & ls & sh & ret & u & (vs & A & L & _) & Body & _ & Loc).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
rewrite C in L;assert(D:FLOOKUP Yi(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(Yh guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Arg & ->).
unfold Ya in Fd;rewrite Loc in Fd;cbn[YCU]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as ->.
apply(Yk5i(set_locals ls(dec_clock s))u child(ValWord found));[exact Arg|intro Eq;apply Non;now injection Eq|exact Body].
Qed.
End QbyW.

Module QdlZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdP QT QN QJ Qao Qa3 QG Qnf Qd9 Qmj Q1f Qac QU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma YeVL {F} g early tail(s u:state 64 F)q f args:
lreach(Seq(If g early panLang.Skip)tail)s q u ->YJ q f args ->
ends_in_return early=true ->allcalls f(If g early panLang.Skip)=[] ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s q u.
Proof.
intros At Here Stops Empty;destruct(lreach_seq _ _ _ _ _ At)as[(-> & _)|[Inside|(v & Guard & Rest)]].
- contradiction.
- pose proof(Yfo _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Guard.
+ apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in Guard;injection Guard as <-;auto.
+ exfalso;exact(YdSJ early Stops s v Guard).
Qed.

Local Lemma Yfu4 {F} k sh name xs tail(s u:state 64 F)q args:
lreach(DecCall k sh name xs tail)s q u ->YJ q name args ->allcalls name tail=[] ->u=s /\args=xs.
Proof.
intros At Here Empty;destruct(Ynb _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b & ls & rt & val & z & _ & _ & _ & Inside)].
- destruct Here as[_ ->];auto.
- pose proof(Yfo _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
Qed.

Theorem YkUh {F}(en caller:state 64 F)q args:
lreach(Yh guestFn_mpt_root)en q caller ->YJ q(strlit "node_hash")args ->
exists v,eval en(panLang.Load One(increment(strlit "m")(n2w 0)))=Some v /\
caller=set_var(strlit "root")v en /\args=[Var Local(strlit "root")] /\v<>ValWord(n2w 0).
Proof.
intros At Here;cbn[Yh guestFn_mpt_root body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(YeVL _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToHash).
destruct(Yfu4 _ _ _ _ _ _ _ _ _ ToHash Here eq_refl)as(S & A).
exists v;split;[exact R|split;[exact S|split;[exact A|]]].
intro Eq;subst v;cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;discriminate G.
Qed.

Import QbyW.
Theorem Yi0N {F}(en caller:state 64 F)q args:
lreach(Yh guestFn_node_hash)en q caller ->YJ q(strlit "node_rlp")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 24)))=Some(ValWord(n2w 0)) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en /\args=[Var Local(strlit "node")].
Proof.
intros At Here;cbn[Yh guestFn_node_hash body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(YeVL _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToRlp).
pose proof(YeQf _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(Yfu4 _ _ _ _ _ _ _ _ _ ToRlp Here eq_refl)as(S & A).
auto.
Qed.




Import QpH.
Local Lemma YjJ3 {F} g args(s t:state 64 F):
code s=Yi ->evaluate(If g(Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;now subst.
- exfalso;exact(Y8e s t args None C E Logic.I).
Qed.

Theorem YgXH {F}(en caller:state 64 F)q args:
code en=Yi ->lreach(Yh guestFn_node_rlp)en q caller ->YJ q(strlit "_node_rlp_fill")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 8)))=Some(ValWord(n2w 0)) /\
(exists tag,eval(set_var(strlit "cached")(ValWord(n2w 0))en)(panLang.Load One(increment(strlit "node")(n2w 0)))=Some(ValWord tag) /\ tag<>n2w 0) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en /\args=[Var Local(strlit "node")].
Proof.
intros C At Here;cbn[Yh guestFn_node_rlp body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(YeVL _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToCheck).
pose proof(YeQf _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(lreach_seq _ _ _ _ _ ToCheck)as[(-> & _)|[Inside|(w & Guard & Rest)]];[contradiction| |].
{ pose proof(Yfo _ _ _ _ _ _ Inside Here)as I;exact(False_rect _ I). }
pose proof(YeQg _ _(YjJ3 _ _(set_var(strlit "cached")(ValWord(n2w 0))en)w C Guard))as Tag.
pose proof(YMq _ _(set_var(strlit "cached")(ValWord(n2w 0))en)_ C Guard)as ->.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(w & _ & End)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Inside)as[(-> & ->)|(b & u & Edge & _)];[|inversion Edge].
destruct Here as[_ ->];auto.
- pose proof(Yfo _ _ _ _ _ _ End Here)as I;exact(False_rect _ I).
Qed.
End QdlZ.

Module QaYD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbFY QdlZ QJ Qao Qch Qax QG QT QN Qaf Qa3 QU Qd9 QcJ QgM Qou Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YcQe(p:prog 64):bool:=
match p with DecCall _ One f[] (DecCall _ One g _ _) =>
bool_decide(f=strlit "scratch_mark") && bool_decide(g=strlit "scratch_alloc")
| _=>false end.
Local Definition YbY0(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:
forallb(YqF YcQe YbY0)(functions guestAst)=true /\
forallb(YaE(YhI YcQe(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI YcQe(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma Yan1 {F}(s:state 64 F)f body ls sh key node:
code s=Yi ->
FLOOKUP Yi f=Some([(strlit "node",One)],(body,sh)) ->
QJ.entry_call s f[Var Local key]body ls sh ->Ya s key node ->
Ya(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(YpR _ _ _ _ _ _ _ _ _[ValWord node]C Decl En
ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_ & ->);reflexivity.
Qed.

Theorem YgLF {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root /\
Ya root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\Ya en(strlit "node")node /\Yl en=Yl root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0) /\
memaddrs en(node+n2w 24)%w /\memory en(node+n2w 24)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(Ygb YcQe(fun _=>false)YbY0 D P _ start en _ C X eq_refl At eq_refl)
as(q & caller & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YbY0 in Name;apply bool_decide_spec in Name;subst f.
destruct(YiJ3 start caller q args C Path Here)
as(root & hsite & hc & hargs & hls & rsite & rc & rargs & rls & Root & HPath & HSite & HEnter & RPath & RSite & REnter & FPath).
destruct(YkUh _ _ _ _ HPath HSite)as(rv & Read & -> & -> & Nonzero).
destruct(Yhm _ _ _ Read)as(node & ->).
destruct(YarT _ _ _ Read)as(addr & E & Mem & Value).
destruct(YHu _ _ _ _ E)as(h & z & H & Z & A);cbn[eval]in Z;injection Z as <-.
injection A as ->;rewrite(proj1 WORD_ADD_0)in Mem,Value.
pose proof(YN _ _ C _ _ Root)as Code.
assert(Key:Ya(set_var(strlit "root")(ValWord node)root)(strlit "root")node)by reflexivity.
lazymatch type of HEnter with QJ.entry_call ?st _ _ _ _ _=>pose proof(Yan1 st _ _ _ _ _ _ Code(proj1(proj2 wrapper_decls))HEnter Key)as HashNode end.
destruct(Yi0N _ _ _ _ RPath RSite)as(Digest & -> & ->).
destruct(YarT _ _ _ Digest)as(address & A24 & D24 & V24).
lazymatch type of HashNode with Ya ?st _ _=>
change(eval st(increment(strlit "node")(n2w 24))=Some(ValWord address))in A24;
rewrite(Ybc st _ _(n2w 24)HashNode)in A24 end.
injection A24 as <-.
lazymatch type of FPath with lreach _ ?en0 _ _=>assert(RlpNode:Ya en0(strlit "node")node)end.
{ eapply Yan1;[exact Code|exact(proj1 wrapper_decls)|exact REnter|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact HashNode. }
lazymatch type of FPath with lreach _ ?st _ _=>destruct(YgXH st _ _ _ Code FPath Here)as(Miss & (tag & Tag & NZ) & -> & ->)end.
destruct(YarT _ _ _ Miss)as(a & Ea & Da & Va).
destruct(YarT _ _ _ Tag)as(b & Eb & Db & Vb).
lazymatch type of RlpNode with Ya ?st _ _=>
change(eval st(increment(strlit "node")(n2w 8))=Some(ValWord a))in Ea;
rewrite(Ybc st _ _(n2w 8)RlpNode)in Ea;
assert(TNode:Ya(set_var(strlit "cached")(ValWord(n2w 0))st)(strlit "node")node)
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode)
end.
lazymatch type of TNode with Ya ?st _ _=>
change(eval st(increment(strlit "node")(n2w 0))=Some(ValWord b))in Eb;
rewrite(Ybc st _ _(n2w 0)TNode),(proj1 WORD_ADD_0)in Eb end.
injection Ea as <-;injection Eb as <-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);unfold lookup_code in Look.
lazymatch type of Look with context[code ?st]=>change(code st)with(code root)in Look end.
rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as _ Eq|discriminate].
subst sh.
exists root,h,node;refine(conj Root(conj H(conj Mem(conj Value(conj _(conj _(conj eq_refl(conj Db(conj _(conj Da(conj Va(conj D24 V24)))))))))))).
- intros ->;apply Nonzero;reflexivity.
- eapply Yan1;[exact Code|exact Fn|exact Enter|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode.
- intros Z;apply NZ.
assert(Eq:panSem.Word tag=panSem.Word(n2w 0))by exact(eq_trans(eq_sym Vb)Z).
now injection Eq.
Qed.

Theorem Yksp {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root /\
Ya root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\Ya en(strlit "node")node /\Yl en=Yl root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct(YgLF start en C At)
as(root & h & n & R & H & D & Read & NZ & N & Frame & T & Non & DC & Miss & _).
exists root,h,n;exact(conj R(conj H(conj D(conj Read(conj NZ(conj N(conj Frame(conj T(conj Non(conj DC Miss)))))))))).
Qed.

Theorem Yksr {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root /\
Ya root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\Ya en(strlit "node")node /\Yl en=Yl root.
Proof.
intros C At;destruct(Yksp start en C At)as(root & h & node & Visit & Handle & D & Read & NZ & Nd & Frame & _).
exists root,h,node;exact(conj Visit(conj Handle(conj D(conj Read(conj NZ(conj Nd Frame)))))).
Qed.

Import QaUs QbFR.
Corollary YiJ9 {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root /\
Ya root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\node<>n2w 0 /\
Ya en(strlit "node")node /\Yl en=Yl root /\
(YHr root h ->YddD en h node).
Proof.
intros C At;destruct(Yksr start en C At)
as(root & h & node & Visit & Handle & Domain & Cell & Live & Local & Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp & rootnode & nodes & kinds & Pool & Data & Read & Child).
rewrite Cell in Read;injection Read as <-;destruct Child as[Z|In];[contradiction|].
change(YddD(Yl en)h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.

Example reflected_root_owners:
YaBu(strlit "mpt_root")=[strlit "build_mpt_indexed";strlit "compute_state_root"].
Proof. vm_compute;reflexivity. Qed.

Theorem Yksq {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
exists rlp,reached QG.entry_call start(Yh guestFn_node_rlp)rlp /\Yl en=Yl rlp.
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(Ygb YcQe(fun _=>false)YbY0 D P _ start en _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(Yd3x QG.entry_call start u q(strlit "_node_rlp_fill")args _ _ _ _ C eq_refl
(proj1 reflected_fill_callers)(proj1 wrapper_decls)Path Here)as(p & s & xs & bindings & Earlier & Call & Act & Local).
set(rlp:=set_locals bindings(dec_clock s))in *.
assert(Visit:reached QG.entry_call start(Yh guestFn_node_rlp)rlp).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
destruct(YgXH rlp _ _ _(YN _ _ C _ _ Visit)Local Here)as(_ & _ & -> & _).
exists rlp;exact(conj Visit eq_refl).
Qed.
End QaYD.

Module QcDE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbFY QaYD Qch Qaf Qao QG Qa3 QJ Qax QN QT QdP.
Open Scope N_scope.
Local Definition root_shape(p:prog 64):bool:=
match p with Dec k One _(Seq(If _ _ panLang.Skip) (DecCall _ One f _ _))=>
bool_decide(k=strlit "root") && bool_decide(f=strlit "node_hash")
|_=>false end.
Local Definition YdTA(f:funname):bool:=bool_decide(f=strlit "mpt_root").
Local Example origin_checks:
forallb(YqF root_shape YdTA)(functions guestAst)=true /\
forallb(YaE(YhI root_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI root_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition arg k:=Var Local(strlit k):exp 64.
Local Example root_args:
allcalls(strlit "mpt_root")(Yh guestFn_build_mpt_indexed)=[[arg "m";arg "out"]] /\
allcalls(strlit "mpt_root")(Yh guestFn_compute_state_root)=[[arg "mpt";arg "root"];[arg "state_mpt";arg "out"]].
Proof. vm_compute;auto. Qed.
Local Example declarations:
FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)) /\
FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)).
Proof. vm_compute;auto. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem Ykty {F}(start root:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn_mpt_root)root ->
exists body en site caller args ls,
reached QG.entry_call start body en /\lreach body en site caller /\YJ site(strlit "mpt_root")args /\
QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls One /\root=set_locals ls(dec_clock caller) /\
((body=Yh guestFn_build_mpt_indexed /\args=[arg "m";arg "out"]) \/
(body=Yh guestFn_compute_state_root /\(args=[arg "mpt";arg "root"] \/args=[arg "state_mpt";arg "out"]))).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(Ygb root_shape(fun _=>false)YdTA D P _ start root _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(YN _ _ C _ _ Path),(proj2(proj2 wrapper_decls))in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(YNI _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(Yfo _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yfo _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YbVq(functions guestAst)name params pc r(strlit "mpt_root")args DF A)as M.
change(In name(YaBu(strlit "mpt_root")))in M;rewrite reflected_root_owners in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct root_args as(BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_build_mpt_indexed)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(Yh guestFn_build_mpt_indexed)))in A;rewrite BA in A;destruct A as[<-|[]];auto.
- rewrite S in Decl;assert(T:pc=Yh guestFn_compute_state_root)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(Yh guestFn_compute_state_root)))in A;rewrite SA in A;destruct A as[<-|[<-|[]]];auto.
Qed.
End QcDE.

Module QcDF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbFY Qaf Qao Qa3 QJ QN QT QdP Qnf Qd9 Qaj7 QamS QapS.
Local Definition index_root_tail:=match Yawf with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma Ygb5 {F} k sh name xs tail(s u:state 64 F)q args:
lreach(DecCall k sh name xs tail)s q u ->YJ q(strlit "mpt_root")args ->name<>strlit "mpt_root" ->
exists v,lchild(DecCall k sh name xs tail)s tail v /\lreach tail v q u.
Proof.
intros R Here Diff;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & v & E & Rest)].
- destruct Here as[X _];congruence.
- inversion E;subst;eexists;split;[exact E|exact Rest].
Qed.
Theorem Yf9L {F}(en caller:state 64 F)q args:
lreach(Yh guestFn_build_mpt_indexed)en q caller ->YJ q(strlit "mpt_root")args ->
exists marked init,
lchild(Yh guestFn_build_mpt_indexed)en Ydz7 marked /\
lchild Ydz7 marked Yawf init /\
let head:=set_var(strlit "i")(ValWord(n2w 0))init in
reached(Yh guestFn_build_mpt_indexed)en Yur head /\
evaluate(Yur,head)=(None,caller) /\
reached(Yh guestFn_build_mpt_indexed)en index_root_tail caller.
Proof.
intros R Here;destruct(Ygb5 _ _ _ _ _ _ _ _ _ R Here ltac:(discriminate))as(m & Mark & R1).
destruct(Ygb5 _ _ _ _ _ _ _ _ _ R1 Here ltac:(discriminate))as(init & New & R2).
destruct(lreach_dec _ _ _ _ _ _ _ R2)as[(-> & _)|(v & Read & R3)];[contradiction|].
injection Read as <-.
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[InLoop|(post & Run & R4)]];[contradiction| |].
{ exact(False_rect _(Yfo _ _ _ _ _ _ InLoop Here)). }
destruct(lreach_seq _ _ _ _ _ R4)as[(-> & _)|[InCall|(end_ & _ & Suffix)]];[contradiction| |].
2:{ exact(False_rect _(Yfo _ _ _ _ _ _ Suffix Here)). }
destruct(lreach_first _ _ _ _ InCall)as[(_ & ->)|(p & s & E & _)];[|inversion E].
exists m,init;split;[exact Mark|split;[exact New|]].
set(head:=set_var(strlit "i")(ValWord(n2w 0))init).
assert(I:reached(Yh guestFn_build_mpt_indexed)en Yawf init)
by exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (YwQ _ _ _ _ Mark)) (YwQ _ _ _ _ New)).
assert(P:reached(Yh guestFn_build_mpt_indexed)en(Seq Yur index_root_tail)head).
{ eapply reached_child;[exact I|apply dec_run;reflexivity]. }
split;[exact(reached_child _ _ _ _ _ _ P(seq_left_run _ _ _))|].
split;[exact Run|exact(reached_child _ _ _ _ _ _ P(seq_right_run _ _ _ _ Run))].
Qed.
End QcDF.

Module QcDG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcDF Qa3Z QbWs Qgc Qf6 Qad Qa30 QaUs QaVU QOc QcF QamS QapS Qdw Qo5 Qfk Qam QG QJ Qd9 Qaf Qaa Qao Qa3 QU QT QN Qaj QcB Qau Qai Qan QQ QaP Qaj7 QHX Qae QJE QbI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,QJ.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Theorem Yjav input ctxt s0 k entry site caller args hdr mark arr n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y7W entry mark arr n ->(0<n ->Yw9 start hdr arr) ->
w2n hdr<=w2n mark ->w2n mark<=w2n Yy ->Ycw entry hdr ->lower<=clock caller ->
Ya caller(strlit "m")mark /\YHr caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yf9L entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached QG.entry_call start Yawf init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(YwQ _ _ _ _ Mark)) (YwQ _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(YpR st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(Yb7H start u M(Yad _ _ _ D)Init)as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
assert(Tu:Ycw u hdr).
{ apply(Yqm entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:YayV head hdr mark).
{ split;[exact(YbYk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(Yn _ _ _ _ _ _ At Head)as Actual.
destruct(YdAL input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph & _ & Handle).
split;[exact Handle|apply(YaBY caller mark Graph)].
apply(YcET input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order
mark head caller Hp Low Owned Inv Head);try assumption.
- intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End QcDG.

Module Qa35.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaYD QcDE QcDG QaUs QbFR Qgc Qf6 Qad Qae QcF QG Qa3 QJ Qao Qaf QT QN QU Qau Qaj Qai Qac QbFY Qd9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:
code s=Yi ->
QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->
Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(YpR s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Definition YhQR {F}(start entry:state 64 F):=exists hdr mark arr n,
Y7W entry mark arr n /\(0<n ->Yw9 start hdr arr) /\
w2n hdr<=w2n mark /\ w2n mark<=w2n Yy /\ Ycw entry hdr.
End Qa35.

Module QbhH.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import QaYD Qa5f QaS QcL Qai Qan QbY QQ QG QT QN QJ Qaf Qaa Qab Qac Qaw.
Open Scope N_scope.
Theorem Ykss {F}(start e:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start(Yh guestFn__node_rlp_fill)e ->
mapped e /\Y7 e /\YaG(w2n YF)(globals e) /\
YbY e Yc3 Yc2 YF.
Proof.
intros M B Prior Saved At;destruct(Yksq start e(proj1 M)At)as(rlp & Visit & Eq).
destruct(YeqP start rlp(Yh guestFn_node_rlp)M B eq_refl Visit)as(Alloc & Layout).
split;[exact(path_mapped _ _ _ _ M At)|split].
- exact(YlZ start e(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
- change(YaG(w2n YF)(globals(Yl e)) /\
YbY(Yl e)Yc3 Yc2 YF).
rewrite Eq;exact(conj Alloc Layout).
Qed.
End QbhH.

Module QbCx.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Qa2Q Qak5 QnY QaCx QaF1 QL0 QwB Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import alignment.
Import Parameters.
Import QaL QwB QaBh Qay1 QaDh Qakw.
 
Lemma YiP7 {F}(s:state 64 F)fr node hp live kinds:holds(Yli kinds live)(memory s) ->live node ->
YOe s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold YOe in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End QbCx.

Module QbqZ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 QN QT QU Qou QcJ Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 QwB Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YblN {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,Ya t(strlit "found")found ->found<>n2w 0 ->
exists c,Ya t(strlit "child")c /\live c /\m c<>panSem.Word(n2w 0).
Lemma YlvH {F}(s t:state 64 F)n i:code s=Yi ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->
evaluate(child_step,s)=(None,t) ->
forall found,Ya t(strlit "found")found ->found<>n2w 0 ->memory s(YmR(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(Ya3 _ _ _ _ Run)as(x & Select & Rest);destruct(Ya3 _ _ _ _ Rest)as(y & Inc & Call).
destruct(YcU _ _ _ _ Select)as(v & Read & ->);pose proof(Yg14 s n i v Nd Idx Read)as ->.
destruct(YcU _ _ _ _ Inc)as(w & ReadI & ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:Ya en(strlit "child")(YmR(memory s)n i))by(unfold en,Ya;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YfZU en t _ f C Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem YlvK {F}(s t:state 64 F)live kinds n i m:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=branch_block ->
Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->YblN s live m ->
evaluate(While YauW child_step,s)=(None,t) ->
(exists j,i<=j<=16 /\Ya t(strlit "i")(n2w j)) /\YblN t live m /\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YauW)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(Yd8r s w G Nz)as(j & J & Small);unfold Ya in J,Idx;rewrite Idx in J;injection J as <-.
assert(Lt:i<16).
{ change(YfG(n2w i)<YfG(n2w 16))in Small;unfold YfG in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ywh child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(Yfxn(dec_clock s)mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next & Ch & When).
pose proof(YlvH(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(YcAx child_step(dec_clock s)mid None eq_refl C Step)as Mem.
assert(Gm:holds(Yli kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:Ya mid(strlit "nd")n)by(unfold Ya;rewrite(Ybl(strlit "nd")child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:YblN mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH(clock mid)ltac:(lia)mid t(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Gm In K Nm Next ltac:(lia)Mmid Sm E)
as((j & Bounds & Final) & Good & Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem YlvG {F}(s t:state 64 F)n fr i live kinds:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=branch_block ->
Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(Yfxm,s)=(None,t) ->
(exists j,i<=j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YblN t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Read & Body & ->);pose proof(YK5 s _ fr 16 _ v Top Cur Read)as ->.
destruct(Ya3 _ _ _ _ Body)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ne:Ya en(strlit "nd")n)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:Ya en(strlit "i")(n2w i))by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:YblN en live(memory s)).
{ intros f Fd Non;unfold en,Ya in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(YlvK en mid live kinds n i(memory s)C Graph In K Ne Ie B eq_refl Init Loop)as((j & Bounds & Idx) & Sel & Mm).
assert(Tm:Ya mid(strlit "top")fr).
{ unfold Ya;rewrite(Ybl(strlit "top")(While YauW child_step)eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(QiQ.header_store mid u _ fr 16(Var Local(strlit "i"))(n2w j)Tm Idx Store)as(L & _ & W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:Ya mid(strlit "found")f).
{ unfold Ya in Fd;rewrite YanL in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c & Ch & Good & Tag);exists c;split;[apply YcI;[discriminate|unfold Ya;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem YlvI {F}(s t:state 64 F)n fr i live kinds:
code s=Yi ->holds(Yli kinds live)(memory s) ->live n ->kinds n=extension_block ->
Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->
evaluate(YbeA,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YblN t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(YpI _ _ _ _ Run)as[(w & Guard & NZ & Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(Ya3 _ _ _ _ Take)as(x & Store & Tail);destruct(Ya3 _ _ _ _ Tail)as(y & Assign & Call).
destruct(QiQ.header_store s x(strlit "top")fr 16(panLang.Const(n2w 1))(n2w 1)Top eq_refl Store)as(Lx & _ & Mx).
assert(Nx:Ya x(strlit "nd")n)by(unfold Ya;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(YcU _ _ _ _ Assign)as(v & Read & ->);pose proof(YK5 x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold YGP in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:Ya en(strlit "child")c)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)).
destruct(Ye41 en t live c Ce Ch Edge Call)as(CT & Live).
pose proof(YcAx Yc75 en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(YfZU en t c f Ce Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem Yhq4 {F}(s t:state 64 F)hp live kinds n fr sp rest i:
mapped s ->Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
YmP s sp(fr::rest) ->w2n hp<=w2n Yy ->live n ->
Ya s(strlit "nd")n ->Ya s(strlit "k")(YnA(kinds n)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(Ywk,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YblN t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_ & Low & Top & Base & _ & _ & Tail).
pose proof(Yaoj _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yq;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\YblN t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[YnA]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YbeA Yamb,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(YbeA,s)=(None,t))in Run.
apply(YlvI s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yde]in Fit.
apply Away;rewrite Yq by(change(dimword 64)with 18446744073709551616 in *;lia);lia. }
all:change(evaluate(Yamb,s)=(None,t))in Run;cbv[Yamb Ywk Yj0 first_loop Yh guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;apply Idle;reflexivity.
destruct(YlvG s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B
ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(Yoo(kinds c));lia)Run)as((j & Bounds & Cell) & Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End QbqZ.

Module QaIi.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 Qou Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Import Qbc QSJ QSK QXD Qfk QCs Qmo.
Import Qanw Qal2 Qaoz QxL Qx4 Qan Qa0.
Import Qfh QwB QaL Qtq.
Import QT Qak Qgn Qea Qbd QgP QmG QaF QaJ.
Import QgV Qae Qat QN Qa7 Qd0.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 QcN QhJ Qa2 ProtectedGlobal.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaaJ.
Import Qgk QhD Quu Q0L Qf2 QSS QRB Qav QJW.
Import Q9L Q52 QsL.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import QapR.
Import QazB Qazf Qaze.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import QaHh QiC Qa1F Qayf QaA0 QlP Qn6.
Import QaCY QoA QnI Qa2H.
Import Qpt QaCZ Qbht Qa7U QaTz.
Import QaUi QbbF QbkP Qna.
Import Qbtm Qbtn QaJA QawD QaBe QaEr.
Import QaRH QaJ7 QaCx Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Import Qaf QG QN QT QU QbD QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QQ QF1 QAW QF0 Qak.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf Qch QaU QcR QaN QEl Qao.
Import QHu QHB QHA Qan Qff Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqS QqX QaZ Qxy Qib.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QLd QQ6.
Import Qm2.
Import QiQ QaX Qfk QaB.
Import QaAe QaLD.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Import Base.
Import Qfh QwB QaL Qou QcJ QaU Qa0T QT QN QU.
Import QaAe Qad QaNO Qat6 QaU4 QaU3 QaGS QbqZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YbBd {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->YmR(memory s)n i<>n|leaf_block=>True end.
Definition Ydfe {F}(s:state 64 F)(ws hp:word 64)lo hi live kinds:=
Yo s hp /\w2n YF<=lo /\lo<=hi /\hi<=w2n ws /\aligned 3 ws /\w2n ws+40<=w2n hp /\
YnC s hp lo hi kinds live /\YLV 0(w2n ws+40)kinds live /\
holds(Yary live)(memory s) /\YbBd s live kinds.




 
Theorem YlQd {F}(s t:state 64 F)ws hp next lo hi live kinds:
Ydfe s ws hp lo hi live kinds ->w2n hp<=w2n next ->Yo t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydfe t ws next lo hi live kinds.
Proof.
intros(H & L1 & L2 & L3 & Al & Room & (Blocks & Graph & Slices) & Sep & Cache & Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local(Yli kinds live) (memory s) (memory t)G Graph).
- apply(holds_local(YKm lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local(Yary live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(Yoo(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold YmR;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
 


 


 
Lemma YlPy {F}(s:state 64 F)hp live kinds node a value:
Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->live node ->
w2n hp<=w2n Yy ->YbY s Yc3 Yc2 YF ->
w2n Yy<=w2n a ->YbDF s node(Yij a value).
Proof.
intros Heap Blocks Graph In Fit(St & Pad & Al & Ap & Rs & Rp)Region.
assert(Above:w2n YF<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds & _);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold Yo in Heap;rewrite Heap in P;injection P as <-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as <-;rewrite Pad in P;injection P as <-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold YnM in Over;lia.
- intros child C(Nz & _);intro Eq;apply(Away child(YdMv s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem YfjB {F}(s t:state 64 F)hp live kinds node q:
mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->
Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->
YbY s Yc3 Yc2 YF ->YN2 s q node ->
evaluate(YGn,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:YbDF en node(Yij a(memory s a))).
{ exact(YlPy en hp live kinds node a(memory s a)Heap Blocks Graph InN Fit Scratch Region). }
exact(YdHI en mid node q(Yij a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
Theorem YlPz {F}(s t:state 64 F)hp next live kinds node q fr:
mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->
Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
live node ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->
YbY s Yc3 Yc2 YF ->YN2 s q node ->
YblE s fr hp live kinds ->evaluate(YGn,s)=(None,t) ->YblE t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved & Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YcC2 s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]].
- apply(YfjB s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- destruct(Safe Pos)as(Above & Disj);apply(YcQk s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf & len & f & Buf & Len & _ & _ & Size & _).
unfold Ya27 in Pos;unfold Ya26;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem YlPA {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:
mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")n ->
Yo s hp ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
live n ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->
YbY s Yc3 Yc2 YF ->YN2 s q n ->
evaluate(YGn,s)=(None,t) ->(forall fr,List.In fr frames ->Y9w s fr hp live kinds) ->
forall fr,List.In fr frames ->Y9w t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low & Room & _);apply(YeuV s t fr hp next live kinds Old).
- intros off O;apply(YfjB s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite Yq by lia;lia.
- intros Susp;exact(YlPz s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
 
Theorem YlQp {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest:
mapped s ->YmP s sp(fr::rest) ->Ydfe s ws hp lo hi live kinds ->
w2n hp<=w2n Yy ->evaluate(Ywk,s)=(None,t) ->
YmP t sp(fr::rest) /\Ydfe t ws hp lo hi live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(Yaoj _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(Ycan s t fr _(proj1 M)Top);assumption).
assert(Ht:Yo t hp)by(unfold Yo;rewrite(YbD(strlit "heap_ptr")_(Ybw _ 4)Ywk(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbvA s t sp fr rest(proj1 M)Stack Run)(conj(YlQd s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest node i:
mapped s ->YmP s sp(fr::rest) ->Ydfe s ws hp lo hi live kinds ->
w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->
Ya s(strlit "k")(YnA(kinds node)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
YOe s fr node hp live kinds ->evaluate(Ywk,s)=(None,t) ->
YOe t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
YblN t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & (Blocks & Graph & _) & _).
destruct(Yhq4 s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(YlQp s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YOe in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YnA]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YbeA Yamb,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(Yamb,s)=(None,t))in Run.
cbv[Yamb Ywk Yj0 first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YcC2 s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold Ya26;unfold Ya27 in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
 


 




 
End QaIi.

Module QbfJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG.
Import QnY Qp6 QbmV.
Import QbI3 QaBh Qad QwB Qan.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qch QaU Qoh QnI QbI3 QbWn QbqP Qm1 QbtA QboP QaSo Qak5 QiM QJ QG Qao Qd9 QbFR QbWo Qbl QaYC.
Import QaA0 Qb2d Qb8Q QcgN QbbY.
Local Example first_checks:YBA gLT gTop /\YBA gTop gR3 /\YBA gR3 gR2 /\YBA gR2 gR1 /\YBA gR1 gR0 /\
YBA gR0 gFr /\YBA gFr gMk /\forallb(YqF mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeS gLT QG.entry_call=[YKD] /\YeS gTop QG.entry_call=[YblZ] /\
YeS gR3 QG.entry_call=[rb3] /\YeS gR2 QG.entry_call=[rb2] /\YeS gR1 QG.entry_call=[rb1] /\
YeS gR0 QG.entry_call=[Yak9] /\YeS gFr QG.entry_call=[fr_dec] /\YeS gMk QG.entry_call=[FB] /\
YeS sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YBA mW mS /\YBA mS mF /\YBA mF mCh /\YBA mCh mK /\YBA mK mR /\YBA mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeS mS QG.entry_call=[Ycap] /\YeS mF QG.entry_call=[YbZo] /\
YeS mCh QG.entry_call=[YbVV] /\YeS mK QG.entry_call=[k_dec] /\
YeS mR QG.entry_call=[Yj0] /\YeS mL QG.entry_call=[Y6W].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 Qou Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Import Qfh QwB QaL Qtq.
Import QT Qak Qgn Qea Qbd QgP QmG QaF QaJ.
Import QgV Qae Qat QN Qa7 Qd0.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import QapR.
Import QazB Qazf Qaze.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx QaHh QiC Qa1F Qayf QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI Qa2H.
Import Qpt QaCZ Qbht Qa7U QaTz.
Import QaUi QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA QawD QaBe QaEr.
Import QaRH QaJ7 QaCx QaS Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Import QLd QQ6.
Import Qm2.
Import QiQ QaX Qfk QaB.
Import QaAe QaLD.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Import Base.
Import Qfh QwB QaL Qou QcJ QaU Qa0T.
Import QaAe Qad QaNO Qat6 QaU4 QaU3 QaGS QbqZ.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qdz.

Import Qag7.
Import Qa6o.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE.

Import Qci Qbu QBh Qab.
Import Qbd9.


Import QcA.
Import QboQ Qa6D QaIh Qa6C QaS0 QbqR QhB Qfx QaHh Qcw.
Import Qdt QbJg Qlp.
Import Qax.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal Qe5 Qa2.
Import QoS Qn6 QiC.

Import Qwe QvJ Qdf QaB Qfk.
Import Qt1 QaS QQ QbyK QEE.
Import Qp6.

Import QbCh QL0 Qad QbY Qaw QlP Qayf QnY QNI QyT Qaqg QbmV Qan.
Import QbCi QaJG QaBh QwB.
Import Qch QaU Qoh QnI QbI3 QbWn QbqP Qm1 QbtA QboP QaSo Qak5 QiM QG Qao Qd9 QbFR QbWo Qbl QaYC.
Import QaA0 Qb2d.
Import QJ.
Import Qaa Qb8Q QcgN QbbY QbqZ QaIi.
Local Opaque evaluate Yi.
Import Qac.


 


 




 


 




 
End QbfJ.

Module QzX.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 Qou Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Import Qbc QSJ QSK QXD Qfk QCs Qmo.
Import Qanw Qal2 Qaoz QxL Qx4 Qan Qa0.
Import Qfh QwB QaL Qtq.
Import QT Qak Qgn Qea Qbd QgP QmG QaF QaJ.
Import QgV Qae Qat QN Qa7 Qd0.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 QcN QhJ Qa2 ProtectedGlobal.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaaJ.
Import Qgk QhD Quu Q0L Qf2 QSS QRB Qav QJW.
Import Q9L Q52 QsL.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import QapR.
Import QazB Qazf Qaze.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import QaHh QiC Qa1F Qayf QaA0 QlP Qn6.
Import QaCY QoA QnI Qa2H.
Import Qpt QaCZ Qbht Qa7U QaTz.
Import QaUi QbbF QbkP Qna.
Import Qbtm Qbtn QaJA QawD QaBe QaEr.
Import QaRH QaJ7 QaCx Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Import Qaf QG QN QT QU QbD QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QQ QF1 QAW QF0 Qak.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf Qch QaU QcR QaN QEl Qao.
Import QHu QHB QHA Qan Qff Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqS QqX QaZ Qxy Qib.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QLd QQ6.
Import Qm2.
Import QiQ QaX Qfk QaB.
Import QaAe QaLD.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Import Base.
Import Qfh QwB QaL Qou QcJ QaU Qa0T QT QN QU.
Import QaAe Qad QaNO Qat6 QaU4 QaU3 QaGS QbqZ.
Import alignment.
Import Parameters SourceSemantics.
Import QbqZ QaIi Qbjm QaVQ Qakw QbI2 QbNf Qfh QauW QAb Qm2 QaGS.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YbAL(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition YdsZ(hp:word64)kinds(live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YF<=w2n(byte_align ptr) /\YbAL ptr len<=w2n hp /\
forall n,live n ->YbAL ptr len<=w2n n \/w2n n+Yde(kinds n)<=w2n(byte_align ptr)).
Definition YbqA(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YbRW kinds live;holds:=fun m=>forall n off,live n ->YRi(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\YdsZ hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma Ybb4(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma YgEz(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite <-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
 
Lemma Yd3V(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=YbAL ptr len.
Proof.
intros Pos;pose proof(YgEz len Pos)as L;rewrite Ybb4;unfold YbAL.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite <-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma Yhmz(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->YbAL ptr len<=w.
Proof.
intros B Al;unfold YbAL.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma Yep1 hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YbqA hp kinds live)m ->holds(YbqA hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A & B & L & V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D & Sp & E & Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
 


Lemma YiyK {F}(s:state 64 F)hp live kinds n:
mapped s ->YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
holds(YbqA hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->Yb2s s hp n.
Proof.
intros M(Room & _)Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Yde]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\YdsZ hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(YcQB s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_ & _ & E & _);pose proof(Yd3V ptr len Pos);lia.
Qed.
Theorem YiyI {F}(s:state 64 F)hp kinds live node:
mapped s ->w2n hp<=w2n Yy ->(forall n,live n ->w2n YF+16<=w2n n) ->
YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
holds(YbqA hp kinds live)(memory s) ->holds(Yary live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->YmR(memory s)node i<>node) ->
YbY s Yc3 Yc2 YF ->
YazY s node hp Yc3 Yc2.
Proof.
intros M Cap High(Fit & Apart)Graph Values Cache In K NotSelf(_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edges);rewrite K in Tag,Edges;cbn[YGP]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w /\ordinaryDomain(node+n2w 168)%w /\YdsZ hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_ & _ & Length & Value).
assert(Geo:forall c,live c ->32<=Yde(kinds c) /\w2n c+Yde(kinds c)<=w2n hp /\w2n YF+16<=w2n c)
by(intros c H;auto using Yoo).
destruct(Geo node In)as(_ & Size & Above);rewrite K in Size;cbn[Yde]in Size.
pose proof(Cache node In)as(Al & _).
apply(Yfxg s(fun c=>live c /\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YF)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom & Spg & End & Disj);pose proof(Yd3V(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[Yde]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+ intros c(Ic & Ne);destruct(Geo c Ic)as(Min & FitC & Hi);destruct(Cache c Ic)as(_ & Dom & Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_ & _ & _ & Disj);pose proof(Yd3V(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+ intros c d(Ic & _) (Id & _);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Yajr;lia].
Qed.
 
Definition YJa {F}(s:state 64 F)(hp:word64)live kinds:=
Yo s hp /\YjG(w2n hp)live kinds /\holds(Yli kinds live)(memory s) /\
(forall n,live n ->w2n YF+16<=w2n n) /\holds(YbqA hp kinds live)(memory s) /\
holds(Yary live)(memory s) /\YbBd s live kinds.
Theorem YdsY {F}(s:state 64 F)hp live kinds node:
mapped s ->YJa s hp live kinds ->w2n hp<=w2n Yy ->live node ->memory s node<>panSem.Word(n2w 0) ->
YbY s Yc3 Yc2 YF ->Y40 s node hp.
Proof.
intros M(H & Blocks & Graph & High & V & Cache & Edges)Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(YiyK s hp live kinds node M Blocks Graph V In K).
- right;exists Yc3,Yc2;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yde]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(Ygs3 s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+ exact(Yf9q s YF hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc3,Yc2;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yde]in Size;lia.
+ exact(YiyI s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem YcO2 {F}(s t:state 64 F)hp next live kinds:
YJa s hp live kinds ->w2n hp<=w2n next ->Yo t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YJa t next live kinds.
Proof.
intros(H & Blocks & Graph & High & Values & Cache & Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(Yli kinds live) (memory s) (memory t)G Graph).
- apply(Yep1 hp next kinds live _ Grow);apply(holds_local(YbqA hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local(Yary live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(Yoo(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold YmR;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
 
Theorem YiyL {F}(s t:state 64 F)hp live kinds fr node:
mapped s ->YJa s hp live kinds ->w2n hp<=w2n Yy ->live node ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->evaluate(YGn,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n Yy /\YJa t next live kinds.
Proof.
intros M(H & Blocks & Graph & High & Values & Cache & Edges)Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n YF<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(YcFc YGn s t hp None ltac:(vm_compute;reflexivity)M H Cap Run Logic.I)as(next & Next & Growth).
assert(Field:forall n off,live n ->off+8<=Yde(kinds n) ->(node<>n \/(off<>8 /\off<>16)) ->off<>24 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(YcTY s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,YaeC kinds live a ->memory t a=memory s a).
{ intros a(n & Nn & [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(Yoo(kinds n));lia)ltac:(right;lia)ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+ subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[Yde];lia)ltac:(right;lia)ltac:(lia)).
+ destruct E as(i & I & ->);exact(Field n(32+i*8)Nn ltac:(rewrite K;cbn[Yde];lia)ltac:(right;lia)ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(Yli kinds live) (memory s) (memory t)Frame Graph).
- apply(Yep1 hp next kinds live _(proj1 Growth));apply(holds_local(YbqA hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & Nn & -> & Fit & K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al & Dom & Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+ destruct(YfX6 s t fr node M Top Nd Data Run)as(buf & bytes & _ & Room & _ & Len & _).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n Yy)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+ pose proof(Yoo(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+ intros i I;unfold YmR;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
 


Theorem YfSf {F}(s:state 64 F)(hp fp sp:word 64)fr node live kinds:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YJa s hp live kinds ->live node ->
YbY s Yc3 Yc2 YF ->
YOe s fr node hp live kinds ->YN2 s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_ & _ & Graph & _).
pose proof(YiP7 s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(YdsY s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YOe in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply YgOd;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];
destruct Input as[(v & len & f & TL & _)|(st & pad & St & Pad & [Ext|(_ & Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c & tag & len & TE & _);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End QzX.

Module QcVA.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 Qou Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Import Qbc QSJ QSK QXD Qfk QCs Qmo.
Import Qanw Qal2 Qaoz QxL Qx4 Qan Qa0.
Import Qfh QwB QaL Qtq.
Import QT Qak Qgn Qea Qbd QgP QmG QaF QaJ.
Import QgV Qae Qat QN Qa7 Qd0.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 QcN QhJ Qa2 ProtectedGlobal.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaaJ.
Import Qgk QhD Quu Q0L Qf2 QSS QRB Qav QJW.
Import Q9L Q52 QsL.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import QapR.
Import QazB Qazf Qaze.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import QaHh QiC Qa1F Qayf QaA0 QlP Qn6.
Import QaCY QoA QnI Qa2H.
Import Qpt QaCZ Qbht Qa7U QaTz.
Import QaUi QbbF QbkP Qna.
Import Qbtm Qbtn QaJA QawD QaBe QaEr.
Import QaRH QaJ7 QaCx Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Import Qaf QG QN QT QU QbD QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QQ QF1 QAW QF0 Qak.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf Qch QaU QcR QaN QEl Qao.
Import QHu QHB QHA Qan Qff Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqS QqX QaZ Qxy Qib.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QLd QQ6.
Import Qm2.
Import QiQ QaX Qfk QaB.
Import QaAe QaLD.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Import Base.
Import Qfh QwB QaL Qou QcJ QaU Qa0T QT QN QU.
Import QaAe Qad QaNO Qat6 QaU4 QaU3 QaGS QbqZ.
Import alignment.
Import Parameters SourceSemantics.
Import QbqZ QaIi Qbjm QaVQ Qakw QbI2 QbNf Qfh QauW QAb Qm2 QaGS.
Open Scope N_scope.
Import QzX.
Local Opaque evaluate Yi.
 
Theorem Yep2 {F}(s t:state 64 F)hp sp live kinds fr rest:
mapped s ->YmP s sp(fr::rest) ->YJa s hp live kinds ->
w2n hp<=w2n Yy ->evaluate(Ywk,s)=(None,t) ->
YmP t sp(fr::rest) /\YJa t hp live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(Yaoj _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(Ycan s t fr _(proj1 M)Top);assumption).
assert(Ht:Yo t hp)by(unfold Yo;rewrite(YbD(strlit "heap_ptr")_(Ybw _ 4)Ywk(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbvA s t sp fr rest(proj1 M)Stack Run)(conj(YcO2 s t hp hp live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem YfSh {F}(s t:state 64 F)hp sp live kinds fr rest node i:
mapped s ->YmP s sp(fr::rest) ->YJa s hp live kinds ->
w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->
Ya s(strlit "k")(YnA(kinds node)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
YOe s fr node hp live kinds ->evaluate(Ywk,s)=(None,t) ->
YOe t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
YblN t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & Blocks & Graph & _).
destruct(Yhq4 s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(Yep2 s t hp sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YOe in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YnA]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YbeA Yamb,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(Yamb,s)=(None,t))in Run.
cbv[Yamb Ywk Yj0 first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YcC2 s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold Ya26;unfold Ya27 in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
 
Theorem YiyO {F}(s t:state 64 F)hp fp sp live kinds frames node:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp frames ->
YJa s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y9w s fr hp live kinds) ->
evaluate(YXy,s)=(None,t) ->
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a) /\
exists q next,YmP t q(q::frames) /\w2n hp<=w2n next<=w2n Yy /\
YJa t next live kinds /\Yagc t(q::frames)next live kinds.
Proof.
intros M Ap Ord Stack Pool In NonHash Lay Ch Wait Run.
pose proof Pool as(Hp0 & Blocks & Graph & Floor & _).
pose proof Ord as(_ & Cap & Lo & Order & Upper & Alh & _);pose proof Ap as(Hp & Fp & Sp).
pose proof(YdsY s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YnA(kinds node))in Tag;subst k.
destruct(YgI5 s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia)Run)as(heap & H & Data & Cur).
destruct(YeUr s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Packed & Nd & _).
pose proof Stack as(_ & _ & Top & Links).
destruct(Yb5z s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Ch Hp Cap Lo Run)
as(q & _ & _ & _ & _ & _ & Old).
destruct(YcFc YXy s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next & Next & Grow).
pose proof H as H';unfold Yo in H';rewrite H' in Next;injection Next as E;subst next.
pose proof(YcO2 s t hp heap live kinds Pool(proj1 Grow)H(fun a B=>Old a(or_introl B)))as Pt.
split;[intros a _ B _;exact(Old a(or_introl B))|].
exists(Ypx(n2w 48)sp),heap;split;[exact Packed|split;[exact Grow|split;[exact Pt|]]].
pose proof Packed as(_ & Lower & _ & _ & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(YeMl s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply Old;[left;exact Older|right;pose proof(Yc0J _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.


 
Theorem YiyN {F}(s t:state 64 F)hp live kinds node sp fr rest:
mapped s ->YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YJa s hp live kinds ->
w2n hp<=w2n Yy ->live node ->YbY s Yc3 Yc2 YF ->
YN2 s fr node ->(forall p,List.In p rest ->Y9w s p hp live kinds) ->evaluate(Y5w,s)=(None,t) ->
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a) /\
exists next,w2n hp<=w2n next<=w2n Yy /\YJa t next live kinds /\YmP t sp rest /\
forall p,List.In p rest ->Y9w t p next live kinds.
Proof.
intros M Packed Nd Pool Cap In Lay Data Rest Run.
pose proof Pool as(Hp & Blocks & Graph & _).
pose proof Packed as(_ & Low & Top & Links);change(Ya s(strlit "top")fr)in Top.
assert(W:forall mid,evaluate(YGn,s)=(None,mid) ->forall a,List.In a(fr::rest) ->memory mid a=memory s a).
{ intros mid E a I;apply(YfjB s mid hp live kinds node fr M Top Nd Hp Blocks Graph In Cap Lay Data E).
pose proof(Yc0J _ _ _ Links a I);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia. }
destruct(Ycux s t sp fr rest(proj1 M)Packed W Run)as(Stack & _).
destruct(Ya3 _ _ _ _ Run)as(mid & Fin & Pop);change(evaluate(YGn,s)=(None,mid))in Fin.
destruct(YiyL s mid hp live kinds fr node M Pool Cap In Lay Top Nd Data Fin)as(next & Grow & P).
destruct(YcU _ _ _ _ Pop)as(v & _ & ->).
split;[intros a A B C;exact(YcQk s mid hp live kinds fr node a M Hp Blocks Graph In A B C Lay Top Nd Data Fin)|].
exists next;split;[exact Grow|split;[exact P|split;[exact Stack|]]].
exact(YlPA s mid rest hp next live kinds node fr M Top Nd Hp Blocks Graph In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.


Theorem YiyP {F}(s u t:state 64 F)hp fp sp fr rest live kinds node i:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YmP s sp(fr::rest) ->
YJa s hp live kinds ->live node ->
YbY s Yc3 Yc2 YF ->
Ya s(strlit "nd")node ->Ya s(strlit "k")(YnA(kinds node)) ->Ya s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
YOe s fr node hp live kinds ->(forall p,List.In p rest ->Y9w s p hp live kinds) ->
evaluate(Ywk,s)=(None,u) ->evaluate(If YbGF YXy Y5w,u)=(None,t) ->
exists frames ptr next,YmP t ptr frames /\YJa t next live kinds /\Yagc t frames next live kinds /\ w2n hp<=w2n next /\ (forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a).
Proof.
intros M Ap Ord Stack Pool In Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(YdVq s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au & Lu & Wu & _).
destruct(Yep2 s u hp sp live kinds fr rest M Stack Pool Cap Scan)as(Su & Pu & ScanWords).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as Room.
intros a B;apply ScanWords;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(YfSh s u hp sp live kinds fr rest node i M Stack Pool Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du & (j & Bj & J) & Sel & Nu).
pose proof(YP _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybl(strlit "nd")Ywk eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbzS s u Ywk _ _ eq_refl Zero Scan)as(found & Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YXy Y5w,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(Y5w,u)=(None,t))in Choice.
pose proof(YfSf u hp fp sp fr node live kinds Mu Au Ord Pu In Lu Du)as Fin.
destruct(YiyN u t hp live kinds node sp fr rest Mu Su Ndu Pu Cap In Lu Fin Wu Choice)as(Saved & next & Grow & P & S & W).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact(YgU7 t rest next live kinds W)|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YXy,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c & Ch & Live & TagC).
pose proof(YgI7 s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y9w u fr hp live kinds).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(Yaoj _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|
split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(YiyO u t hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Live TagC Lu Ch
ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(Saved & q & next & S & Grow & P & Frames).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact Frames|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
Qed.


 
Theorem YfSe {F}(s t:state 64 F)hp sp fr rest live kinds:
mapped s ->Y7 s ->YmP s sp(fr::rest) ->YJa s hp live kinds ->
Yagc s(fr::rest)hp live kinds ->
YbY s Yc3 Yc2 YF ->evaluate(Yj0,s)=(None,t) ->
exists frames ptr next,YmP t ptr frames /\YJa t next live kinds /\Yagc t frames next live kinds /\ w2n hp<=w2n next /\ (forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->~Yvg live kinds a ->memory t a=memory s a).
Proof.
intros M(heap & fp & ptr & (H & Fp & Sp) & Ord)Stack Pool((LowFr & Room & node & i & In & Bound & Ncell & Cur & Data) & Wait)Lay Run.
pose proof Pool as(Hp & _ & Graph & _);unfold Yo in Hp;rewrite Hp in H;injection H as <-.
pose proof Stack as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(YdH _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
pose proof(YK5 s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdH _ _ _ _ _ _ A)as(k & b & ReadK & B & ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=YnA(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(Kv:k=ValWord(YnA(kinds node)))by(apply(YK5 u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdH _ _ _ _ _ _ B)as(c & d & [= <-] & D & ->);destruct(YdH _ _ _ _ _ _ D)as(f & last & [= <-] & E & ->).
destruct(Ya3 _ _ _ _ E)as(mid & Scan & Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(K:Ya en YbF fr /\Ya en(strlit "nd")node /\Ya en(strlit "k")(YnA(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Pack:YmP en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(YiyP en mid last hp fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool In Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)
as(frames & nextptr & next & Final & P & Walk).
exists frames,nextptr,next;split;[repeat(apply YbLB;[discriminate|]);exact Final|].
exact(conj P Walk).
Qed.
Theorem YiyJ {F}(s t:state 64 F)hp sp fr rest live kinds:
mapped s ->Y7 s ->YmP s sp(fr::rest) ->YJa s hp live kinds ->
Yagc s(fr::rest)hp live kinds ->
YbY s Yc3 Yc2 YF ->evaluate(Yj0,s)=(None,t) ->
exists frames ptr next,YmP t ptr frames /\YJa t next live kinds /\Yagc t frames next live kinds.
Proof.
intros. pose proof(YfSe s t hp sp fr rest live kinds)as Hfr.
repeat match type of Hfr with ?A -> _ => let HA := fresh in assert(HA:A)by assumption;specialize(Hfr HA);clear HA end.
destruct Hfr as(frames & ptr & next & Stack & Pool & Walk & _);exists frames,ptr,next;auto.
Qed.
End QcVA.

Module QbhI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QbqP Qwe Qoh QvJ Qdf QaB Qfk.
Import Qm1 Qt1 QaS QQ Qaa QbyK Qaw QEE QG.
Import QnY Qp6 QbmV.
Import QbI3 QaBh Qad QwB Qan.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QbCh QaSo QboP Qak5 QL0 Qad QbY Qaw QlP Qayf QnI QnY QJ Qbl QNI QyT Qaqg QbmV Qan.
Import Parameters.
Import QbCi QaJG QaBh QwB.
Import Qch QaU Qoh QnI QbI3 QbWn QbqP Qm1 QbtA QboP QaSo Qak5 QiM QJ QG Qao Qd9 QbFR QbWo Qbl QaYC.
Import QaA0 Qb2d Qb8Q QcgN QbbY.
Local Example first_checks:YBA gLT gTop /\YBA gTop gR3 /\YBA gR3 gR2 /\YBA gR2 gR1 /\YBA gR1 gR0 /\
YBA gR0 gFr /\YBA gFr gMk /\forallb(YqF mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeS gLT QG.entry_call=[YKD] /\YeS gTop QG.entry_call=[YblZ] /\
YeS gR3 QG.entry_call=[rb3] /\YeS gR2 QG.entry_call=[rb2] /\YeS gR1 QG.entry_call=[rb1] /\
YeS gR0 QG.entry_call=[Yak9] /\YeS gFr QG.entry_call=[fr_dec] /\YeS gMk QG.entry_call=[FB] /\
YeS sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YBA mW mS /\YBA mS mF /\YBA mF mCh /\YBA mCh mK /\YBA mK mR /\YBA mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeS mS QG.entry_call=[Ycap] /\YeS mF QG.entry_call=[YbZo] /\
YeS mCh QG.entry_call=[YbVV] /\YeS mK QG.entry_call=[k_dec] /\
YeS mR QG.entry_call=[Yj0] /\YeS mL QG.entry_call=[Y6W].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 Qou Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Import Qfh QwB QaL Qtq.
Import QT Qak Qgn Qea Qbd QgP QmG QaF QaJ.
Import QgV Qae Qat QN Qa7 Qd0.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import QapR.
Import QazB Qazf Qaze.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx QaHh QiC Qa1F Qayf QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI Qa2H.
Import Qpt QaCZ Qbht Qa7U QaTz.
Import QaUi QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA QawD QaBe QaEr.
Import QaRH QaJ7 QaCx QaS Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Import QLd QQ6.
Import Qm2.
Import QiQ QaX Qfk QaB.
Import QaAe QaLD.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Import Base.
Import Qfh QwB QaL Qou QcJ QaU Qa0T.
Import QaAe Qad QaNO Qat6 QaU4 QaU3 QaGS QbqZ.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qdz.

Import Qag7.
Import Qa6o.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE.

Import Qci Qbu QBh Qab.
Import Qbd9.


Import QcA.
Import QboQ Qa6D QaIh Qa6C QaS0 QbqR QhB Qfx QaHh Qcw.
Import Qdt QbJg Qlp.
Import Qax.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal Qe5 Qa2.
Import QoS Qn6 QiC.

Import Qwe QvJ Qdf QaB Qfk.
Import Qt1 QaS QQ QbyK QEE.
Import Qp6.

Import QbCh QL0 Qad QbY Qaw QlP Qayf QnY QNI QyT Qaqg QbmV Qan.
Import QbCi QaJG QaBh QwB.
Import Qch QaU Qoh QnI QbI3 QbWn QbqP Qm1 QbtA QboP QaSo Qak5 QiM QG Qao Qd9 QbFR QbWo Qbl QaYC.
Import QaA0 Qb2d.
Import QJ.
Import Qaa Qb8Q QcgN QbbY QbqZ QaIi.
Local Opaque evaluate Yi.
Import Qac.
Import QbfJ QzX QcVA.
 
Definition YcOT {F}(s:state 64 F)live kinds:=mapped s /\Y7 s /\
YbY s Yc3 Yc2 YF /\
exists sp frames hp,YmP s sp frames /\YJa s hp live kinds /\Yagc s frames hp live kinds.
Definition YfSg {F}(x:state 64 F)hp live kinds node:=mapped x /\Y7 x /\
Ya x(strlit "node")node /\YJa x hp live kinds /\live node /\memory x node<>panSem.Word(n2w 0) /\
YbY x Yc3 Yc2 YF.
Theorem YilR {F}(w u:state 64 F)live kinds vnd vk:YcOT w live kinds ->
eval(dec_clock w)YdHh=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(Ywk,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,YmP u sp(fr::rest) ->exists node,Ya u(strlit "nd")node /\YN2 u fr node.
Proof.
intros(M & Ar & Lay & sp0 & frames0 & hp & Pk & Pool & Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_ & _ & Top & _);cbn[YDu]in Top.
pose proof Pu as(_ & _ & Tu & Lu);cbn[YDu]in Tu;destruct Lu as(_ & Nz & _).
assert(Keep:FLOOKUP(locals u)YbF=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbF)
by exact(YeV YbF(Ywk,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbF in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr & Room & n & i & Inn & Bi & Ncell & Cur & Data) & Wait).
pose proof Pool as(Hp & _ & Graph & _);unfold Yo in Hp.
pose proof Pk as(G & Low & Top & Links);cbn[YDu]in Top.
assert(Top0:Ya(dec_clock w)YbF fr0)by exact Top.
pose proof(YK5 _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YnA(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YnA(kinds n)))by(apply(YK5 _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YnA(kinds n))))in Scan.
assert(K:Ya en YbF fr0 /\Ya en(strlit "nd")n /\Ya en(strlit "k")(YnA(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Me:mapped en)by exact M.
assert(Pack:YmP en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' & fp & sp' & (H' & Fp & Sp') & Ord).
rewrite Hp in H';injection H' as <-;rewrite G in Sp';injection Sp' as <-.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(YfSh en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du & _).
destruct(Yep2 en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su & Pu' & _).
destruct(YdVq en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au & Lu & _ & _).
pose proof Pu as(_ & _ & Tf & _);pose proof Su as(_ & _ & Tf0 & _);cbn[YDu]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YP _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeV(strlit "nd")(Ywk,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(YfSf u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)Yj0=true /\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)Yj0=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yix3 {F}(w u:state 64 F)live kinds:YcOT w live kinds ->
child_run Y6W w Y6W u ->YcOT u live kinds.
Proof.
intros(M & Ar & Lay & sp & frames & hp & Pk & Pool & Frames)Edge.
destruct(Ydei w u Edge)as(_ & _ & Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(Ydei w u Edge)as((g & Eg & Ng) & _ & _);pose proof Pk as(_ & _ & Top & _);cbn[YDu]in Top.
unfold YjV,Yyv in Eg;cbn[eval]in Eg;unfold Ya,YbF in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as <-;apply Ng;reflexivity. }
destruct(YiyJ(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)
as(frames' & ptr & next & Pk' & Pool' & Frames').
destruct dwalk_sponge as(Cs & Cp).
split;[exact(YP _ _ _ _ Run Md)|split;[exact(YbSj(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold YbY in *;
rewrite(YbD _ _(Ybw(strlit "keccak_st")8)Yj0 Cs(dec_clock w)u _(proj1 Md)Run),
(YbD _ _(Ybw(strlit "keccak_pad")8)Yj0 Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem YiMH {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start YKD s ->
exists x,reached QG.entry_call start FB x /\reached FB x Y6W s /\
(Yhlc x ->exists h live kinds,loop_inv s h live kinds) /\
(forall hp live kinds node,YfSg x hp live kinds node ->YcOT s live kinds).
Proof.
intros C R.
destruct first_checks as(B1 & B2 & B3 & B4 & B5 & B6 & B7 & _);destruct first_sites as(_ & S2 & S3 & S4 & S5 & S6 & S7 & S8 & _).
pose proof B6 as(Dc0 & _);pose proof B7 as(DcF & _).
 
destruct(YaMn _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2 & x2 & R2 & E2 & M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
 
destruct(YaMn _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3 & x3 & R3 & E3 & M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
 
destruct(YaMn _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4 & x4 & R4 & E4 & M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(YaMn _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5 & x5 & R5 & E5 & M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(YaMn _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6 & x6 & R6 & E6 & M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
 
destruct(YaMn _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7 & x7 & R7 & E7 & M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YiRw in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(Yakc gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qaf.YN _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
 
destruct(YaMn _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8' & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(Yakc gFr(fun _=>false)DcF _ _ _ _ _ _(Qaf.YN _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 Y6W(set_var(strlit "top")vt x2)).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
exists x8;split;[exact R8|split;[exact At0|split]].
{ intro Entry.
destruct Entry as(h & node & M & Arena & Node & (hp & live & kinds & Pool & Typed & In) & Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & Alh & _).
pose proof Pool as(out & dst & sec & HpP & _ & _ & _ & Work & _ & _ & _ & Blocks & Graph & _).
rewrite HpP in Hp;injection Hp as <-.
assert(Floor:w2n YF<=w2n h)by(unfold Ygm in Work;pose proof(N.le_max_l(w2n YF)(w2n out+40));lia).
assert(Floor':w2n YF<=w2n hp)by(pose proof Pool as(_ & _ & _ & _ & _ & _ & Rm & _);lia).
pose proof(YcT0 _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YnA(kinds node))in Tag;subst tg.
 
pose proof EnM as(vsm & Avm & Lm & _);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
 
pose proof EnA as(vsa & Ava & La & _);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YyY in La;destruct(_ && _)%bool in La;[injection La as <- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y7 za)by(exact(YbyL st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_ & _ & Be & _).
apply(Yya(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0 & low & Gp & Gf & Above & Room & -> & MemA & Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=Ypx(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:Ya entry(strlit "fr")q /\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y40 entry node hp).
{ apply(Ybn0 x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y7 entry)by exact Az;pose proof Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
rewrite H0 in Ap;injection Ap as <-;rewrite Sq in As;injection As as <-.
assert(TagE:memory entry node=Word(YnA(kinds node)))by(change(memory za node=Word(YnA(kinds node)));rewrite MemA;exact Mem0).
 
assert(Setup:evaluate(Yats,entry)=(None,x2)).
{ rewrite Yg5M;exact(QiM.normal_sequence _ _ _ _ _ E0(QiM.normal_sequence _ _ _ _ _ E8
(QiM.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_ & Fit' & Low' & _).
destruct(Yc0K entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack & Child & LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as <-.
destruct(Ye2U entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next & Next & Grow & Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Ye20 entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')
ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(YdTB entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in *;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y7 head)by exact(Yc66 entry x2 None Me Ae Setup Logic.I).
 
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YglS.
eapply reached_child;[|apply seq_left_run].
change YKD with YKD.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(Ydwj x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next
(fun k K=>YgLG x8 head _ k Cx At K)
(YbN _ _ _ _ At)(QNI.reached_byte_order _ _ _ _ At)Old)as(PH & DH).
assert(Frames:Yagc head[q]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YOe in *;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(YP _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Yc3M x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M & Arena & Node & Pool & In & NonHash & Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & Alh & _).
pose proof Pool as(HpP & Blocks & Graph & Floor & _);unfold Yo in HpP.
rewrite HpP in Hp;injection Hp as <-.
assert(Floor':w2n YF<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(YdsY _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=YnA(kinds node))in Tag;subst tg;clear NonHash.
 
pose proof EnM as(vsm & Avm & Lm & _);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
 
pose proof EnA as(vsa & Ava & La & _);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yi)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YyY in La;destruct(_ && _)%bool in La;[injection La as <- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y7 za)by(exact(YbyL st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_ & _ & Be & _).
apply(Yya(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0 & low & Gp & Gf & Above & Room & -> & MemA & Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=Ypx(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:Ya entry(strlit "fr")q /\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y40 entry node hp).
{ apply(Ybn0 x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y7 entry)by exact Az;pose proof Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
rewrite H0 in Ap;injection Ap as <-;rewrite Sq in As;injection As as <-.
assert(TagE:memory entry node=Word(YnA(kinds node)))by(change(memory za node=Word(YnA(kinds node)));rewrite MemA;exact Mem0).
 
assert(Setup:evaluate(Yats,entry)=(None,x2)).
{ rewrite Yg5M;exact(QiM.normal_sequence _ _ _ _ _ E0(QiM.normal_sequence _ _ _ _ _ E8
(QiM.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_ & Fit' & Low' & _).
destruct(Yc0K entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack & Child & LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as <-.
destruct(Ye2U entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next & Next & Grow & Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Ye20 entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')
ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(YdTB entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yy)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in *;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y7 head)by exact(Yc66 entry x2 None Me Ae Setup Logic.I).
 
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YglS.
eapply reached_child;[|apply seq_left_run].
change YKD with YKD.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(YcO2 x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Yagc head[q]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YOe in *;destruct(kinds node);exact Data]]]]. }
split;[exact(YP _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(Yc3M x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem Yi1u {F}(start:state 64 F):code start=Yi ->
forall w,reached QG.entry_call start Y6W w ->
exists x,reached QG.entry_call start FB x /\reached FB x Y6W w /\
(Yhlc x ->exists h live kinds,loop_inv w h live kinds) /\
(forall hp live kinds node,YfSg x hp live kinds node ->YcOT w live kinds).
Proof.
intros C w R;remember Y6W as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold Y6W in L;discriminate L|subst q].
destruct(classical_dec(p=Y6W))as[->|Other].
- destruct(IH eq_refl)as(x & Rx & Lx & Ty & Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+ intro T;destruct(Ty T)as(h & live & kinds & I);exists h,live,kinds;exact(Yjzh s u h live kinds I Edge).
+ intros hp live kinds node WR;exact(Yix3 s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(Yarb start s u p C Other Prev Edge)as(-> & ->);exact(YiMH start s C Prev).
Qed.
 
Definition Yjg2 {F}(x:state 64 F):=exists node hp live kinds,Ya x(strlit "node")node /\
memory x node<>panSem.Word(n2w 0) /\YJa x hp live kinds /\live node.
Theorem YjEf {F}(start:state 64 F):code start=Yi ->YiKc start ->
(forall x,reached QG.entry_call start FB x ->YlEL x \/YlPw x \/Yjg2 x) ->
Ya6h QG.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(Yh1E start u C R)as(w & vnd & vk & Rw & En & Ek & Sc & Path).
destruct(Yi1u start C w Rw)as(x & Rx & Lx & Ty & Wi).
destruct(Setup x Rx)as(M & Ar & Lay).
destruct(Cl x Rx)as[(h & node & Nd & T)|[Wt|(node & hp & live & kinds & Nd & Tag & P & In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' & live & kinds & I).
destruct(YhYk w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' & Nd' & D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node & Nd & D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(YilR w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' & Nd' & D).
exists node';split;[exact Nd'|exact D].
Qed.
 


Lemma YiyM {F}(a b:state 64 F)hp live kinds:Yl a=Yl b ->YJa a hp live kinds ->YJa b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold YJa,Yo,YbBd,YmR in *;rewrite <-Mem,<-Gl;exact P.
Qed.
End QbhI.

Module QbhJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QJ QQ QT QN Qaj QdC QcB QcL Qax Qiq QG3 Qf9 QbP Qjv Qau QcS Qaw QbyU Qbjt QaYC Qqt QkC QaVR Qdn Qb6 QaEq QxP Qjs.
Open Scope N_scope.
Theorem YdK7 {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->Ydu7 start.
Proof.
intros M B P u At.
destruct(YhG _ M B(YhK _(proj1 M)P))as[Prior Saved].
exact(YlZ start u(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
Qed.

Import QmY.
Local Opaque Y9t Yi panSem.evaluate YaZ.
Local Lemma Yk3N: YdVB<=Yd3A.
Proof. vm_compute;discriminate. Qed.

Theorem YjEl {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->Ygw start ->
Ya6h QG.entry_call start ->
Ycj QG.entry_call start(Yh guestFn_mpt_root)Y6T.
Proof.
intros M B P Measured;set(root:=QG.entry_call).
pose proof(YdBm start M(YdK7 start M B P)
(YdF0 root start M Measured))as Walk.
pose proof(Yk3O root start Walk)as Fill.
assert(Unit:Ycj root start(Yh guestFn__node_rlp_fill)Yd3A).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _(Fill s r t k At Map Run Fin Work)Yk3N). }
pose proof(Y8I root start Y9t _ _ _ _ Yd3A(YcEf root start)YbXj Unit)as Seed.
pose proof(YoB YNJ(fun m=>Ykr root start(YaZ m))
(Ya1P root start)YbAr _ Seed)as Env.
exact(Env _ _ _ _ _ YcNC YlF0).
Qed.
End QbhJ.

Module Q6p.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbY Qa35 QbhH QaYC QG QJ Qao Qa3 QT QN QU Qac QQ Qau Qaj QdC QcB Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaYD QaIi QbfJ QzX QbhI.
Definition YbQO {F}(start:state 64 F):=forall node h en site caller args,
reached QG.entry_call start(Yh guestFn_compute_state_root)en ->
lreach(Yh guestFn_compute_state_root)en site caller ->YJ site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->
memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->
exists hp live kinds,YJa caller hp live kinds /\live node.




Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q22 QT Qkq Qau Qaj Qq1 QcB QQ Qkx QJ Qi1 Qq4 QqN QN QyG QYD QG QnM Q2W Qqt.

Open Scope N_scope.

Import QbhJ.
Import Qa35.
End Q6p.

Module Qa78.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14 QOc.
Import QaVU Qb1W QboM Qai.

Import Qf6 Qau Qaj Qad QaM Qa30 Qgc QbFS Qbjs QeF Qfh Qak5 Qa3Z QapS QwB Qdz.
Import QaUs QanQ QQ.
Definition YbPE {F}(start:state 64 F):=forall row t h arr n i,
reached QG.entry_call start YkH row ->Ya row(strlit "m")h ->YHr row h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yod row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(YkH,row)=(None,t) ->YHr t h /\Yod t arr h n.
Theorem Yk7y {F}(start head t:state 64 F)mark arr n:
mapped start ->base_addr start=n2w sourceBase ->YbPE start ->
reached QG.entry_call start Yur head ->Ya head(strlit "m")mark ->
YHr head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
evaluate(Yur,head)=(None,t) ->YHr t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached Yur head Yur s ->Ya s(strlit "m")mark ->
YHr s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->
evaluate(Yur,s)=(None,t) ->YHr t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YkH,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YkH,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ YkH eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(Ybtc start(dec_clock s)YkH M Base eq_refl Row)as(key & K & Kr & _).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu & Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybl(strlit "m")YkH eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+ unfold Ya;rewrite(Ybl(strlit "slice_arr")YkH eq_refl _ _ _ B Logic.I);exact A.
+ unfold Ya;rewrite(Ybl(strlit "n")YkH eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End Qa78.

Module QN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcDF Qa3Z QbWs Qgc Qf6 Qad Qa30 QaUs QaVU QOc QcF QamS QapS Qdw Qo5 Qfk Qam QG QJ Qd9 Qaf Qaa Qao Qa3 QU QT QN Qaj QcB Qau Qai Qan QQ QaP Qaj7 QHX Qae QJE QbI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,QJ.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Import Qa78 QbI4 Qdj QeF Qfk.
Definition Y0q {F}(start:state 64 F)(arr:word 64):=
forall key,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition YaNN {F}(start entry:state 64 F):=exists mark arr n,
Y7W entry mark arr n /\(0<n ->Y0q start arr) /\w2n mark<=w2n Yy.
Theorem YiFI input ctxt s0 k entry site caller args mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YJ site(strlit "mpt_root")args ->
YbPE start ->
Y7W entry mark arr n ->(0<n ->Y0q start arr) ->
w2n mark<=w2n Yy ->
Ya caller(strlit "m")mark /\YHr caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yf9L entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached QG.entry_call start Yawf init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(YwQ _ _ _ _ Mark)) (YwQ _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(YpR st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(Yb7H start u M(Yad _ _ _ D)Init)as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:YHr head mark).
{ apply(YaBY head mark(YbYk u mark Owned));exact(YcPe head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(YcXF entry head mark arr n Call Keys Old)as(Ar & Count & V).
pose proof Call as(_ & _ & _ & Bound & Space & _).
assert(Inv:=Yk7y start head caller mark arr n M(Yad _ _ _ D)Rows
(Yn _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybl(strlit "m")Yur eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QN8.

Module QNm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbFY QaYD Qch Qaf Qao QG Qa3 QJ Qax QN QT QdP.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f[] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(YqF builder_shape builder_named)(functions guestAst)=true /\
forallb(YaE(YhI builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qd9 Qa35 Qgc QeF Qad QcF Qf6 Qae QU.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition Yf6f: list(list(exp 64)):=
[[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition YZl: list(list(exp 64)):=
[[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:
YaBu(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\
allcalls(strlit "build_mpt_indexed")(Yh guestFn_payload_header)=Yf6f /\
allcalls(strlit "build_mpt_indexed")(Yh guestFn_execute_block)=YZl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:
FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)) /\
FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:
FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YgLk {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->
exists body en site caller args ls,
reached QG.entry_call start body en /\lreach body en site caller /\YJ site(strlit "build_mpt_indexed")args /\
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One /\entry=set_locals ls(dec_clock caller) /\
((body=Yh guestFn_payload_header /\In args Yf6f) \/
(body=Yh guestFn_execute_block /\In args YZl)).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(Ygb builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(YN _ _ C _ _ Path),builder_decl in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(YNI _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(Yfo _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yfo _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YbVq(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(YaBu(strlit "build_mpt_indexed")))in M;rewrite(proj1 lists_checked)in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct lists_checked as(_ & BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite <-BA;exact A].
- rewrite S in Decl;assert(T:pc=Yh guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite <-SA;exact A].
Qed.

Definition Ybok {F}(start caller:state 64 F)args:=exists hdr mark arr n out,
extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\
Yo caller mark /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\Yod caller arr mark n /\
(0<n ->Yw9 start hdr arr) /\w2n hdr<=w2n mark /\w2n mark<=w2n Yy /\Ycw caller hdr.
Theorem Yfx2 {F}(start caller:state 64 F)args ls:
code caller=Yi ->
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yh guestFn_build_mpt_indexed)ls One ->
Ybok start caller args ->YhQR start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr & mark & arr & n & out & Args & Hp & Bound & Room & Values & Order & Low & Cap & Tab).
destruct(YpR caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_ & ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold Y7W;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End QNm.

Module QbCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa3 QJ Qao Qaa Qd9 QdP QbmR Qb8j Qa89 QQ QdB QaP QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ybi4 {F} p tail(s caller:state 64 F)site name args:
lreach(Seq p tail)s site caller ->YJ site name args ->allcalls name p=[] ->
exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Inside|Right]];[contradiction| |exact Right].
pose proof(Yfo _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition YdyI(p:prog 64):=forall F(s caller:state 64 F)q args hdr,
mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
lreach p s q caller ->YJ q(strlit "build_mpt_indexed")args ->
exists u,reached p s YbHR u /\lreach YbHR u q caller /\mapped u /\
locals u=locals s /\globals u=globals s /\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).

Local Lemma Yi1V:YdyI YbHR.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma Yi1W x p:
allcalls(strlit "build_mpt_indexed")x=[] ->Ydy3 x ->YdyI p ->YdyI(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(Ybi4 _ _ _ _ _ _ _ Path Call Empty)as(u & Run & Sub).
destruct(Frame F s u hdr(n2w 0)M H Fit Low Run)as(L & G & _).
assert(Hu:Ya u(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F u caller q args hdr(YP _ _ _ _ Run M)Hu Low Fit Sub Call)
as(v & Re & Lex & Mv & Lv & Gv & Words).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem Yi2I:YdyI Ybsp.
Proof.
unfold Ybsp;cbn[YfU Yh guestFn_payload_header body].
repeat first[exact Yi1V|apply Yi1W;[reflexivity|first[exact Yf6j|eapply YdyU;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QbCy.

Module QbJh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QaP Qao QJ Qa3 Qd9 Qaa Qae Qad Qat QbCy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YcJZ {F}(s caller:state 64 F)key tail n hp q args:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->
let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in
lreach p s q caller ->YJ q(strlit "build_mpt_indexed")args ->
exists b,reached p s tail b /\lreach tail b q caller /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
globals b=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w n))) /\
w2n hp+n<=w2n(Yaa hp(n2w n)) /\w2n(Yaa hp(n2w n))<=w2n Yy.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(r & b & Step & Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply YwQ,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt |- _ =>
destruct(YpR s _ _ pc ls rt _ _ _[ValWord(n2w n)] (proj1 M)Yet E eq_refl)as(-> & ->)end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _ =>
destruct(YdK en z(n2w n)val(proj1 M)eq_refl R)as(ptr & Ptr & Room & Limit & -> & Mem & G);
pose proof(YP _ _ _ _ R M)as Map end.
change(Yo s ptr)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End QbJh.

Module QbNt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QaP Qao QJ Qa3 Qd9 Qaa Qae Qad Qat QbCy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbJh QbqO QbmR QdB Qnf QcJ QZ Qak QdP QPi QY.
Theorem YksB {F}(s caller:state 64 F)si pl hp site args:
mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->
Yo s hp ->8<=w2n hp ->w2n hp<=w2n Yy ->
lreach YfU s site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists u,reached YfU s YbHR u /\lreach YbHR u site caller /\mapped u /\Ya u(strlit "h")hp /\Ya u(strlit "pl")pl /\
globals u=globals s |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 248))) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(Yaa hp(n2w 248)) /\w2n(Yaa hp(n2w 248))<=w2n Yy.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(YkL(strlit "si")0)YcSH)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Sub)];[contradiction|].
destruct(Yhm _ _ _ Read)as(w & ->);destruct(YJV _ _ _ _ Read)as(x & X & W).
unfold Ya in X,Si;rewrite Si in X;injection X as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> & _)|(raw & ReadRaw & Tail)];[contradiction|].
destruct(YcJZ(set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s))caller(strlit "h")Ybsp 248 hp site args M Ptr Cap eq_refl Tail Here)
as(b & First & R & Mb & L & Mem & G & Room & Fit).
assert(H:Ya b(strlit "h")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:Ya b(strlit "pl")pl)by(unfold Ya;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yi2I F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(Yaa hp(n2w 248)));lia)R Here)
as(u & Stores & Lex & Mu & Lu & Gu & Words).
assert(V:exists w,raw=ValWord w)by(exact(Yhm _ _ _ ReadRaw)).
destruct V as(w & ->).
exists u;split.
{ eapply Yn;[|exact Stores];eapply Yn;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold Ya in *;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End QbNt.

Module Qdl0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfM QbCy Qd9 QJ Qao Qa3 QT QN Qnf QdB QU QaP Qa89 QagT QaJ QaM QacU Qaa QQ Qbd QnH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycji(p:prog 64):=forall F(s caller:state 64 F)h pl q args,
mapped s ->Ya s(strlit "h")h ->Ya s(strlit "pl")pl ->w2n h+248<=dimword 64 ->
lreach p s q caller ->YJ q(strlit "build_mpt_indexed")args ->
exists u,reached p s YM7 u /\lreach YM7 u q caller /\mapped u /\Ya u(strlit "h")h /\Ya u(strlit "pl")pl /\
forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma Yh9V:Ycji YM7.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:YyK(strlit "h")addr=Some off ->off<248 ->Ycji tail ->
Ycji(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(Ybi4 _ _ _ _ _ _ _ R C eq_refl)as(u & S & Rest).
pose proof(proj1(Ybi _ _ _ _ S))as L.
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite L;exact H).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
destruct(Tail F u caller h pl q args(YP _ _ _ _ S M)Hu Pu Fit Rest C)
as(v & At & Lex & Mv & Hv & Pv & Keep).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma Yh9f k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->Ycji tail ->
Ycji(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & b & Step & Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached(DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply YwQ,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _ =>
destruct Enter as(vs & A & Look & _);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(Ya16 _ _ _ _(dec_clock s)_ _ Look(proj1 M)Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in * end.
assert(Hb:Ya b(strlit "h")h)by(apply Yav;assumption).
assert(Pb:Ya b(strlit "pl")pl)by(apply Yav;assumption).
destruct(Tail F b caller h pl q args(YP _ _ _ _ Call M)Hb Pb Fit Rest C)as(v & At & Lex & Mv & Hv & Pv & Keep).
exists v;split;[exact(Yn _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem Yh9L:Ycji Ycfa.
Proof.
unfold Ycfa,byte_tail,marked_tail;cbn[prefix_target Ychb YfU Yh guestFn_payload_header body].
repeat first[exact Yh9V|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply Yh9f;[discriminate|discriminate|]].
Qed.
End Qdl0.

Module QbNu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdl0 QaSm QbCy QfM QdB Qc2 Q3z Qbc Qa0 QbY QPi QaP QQ QT QN QU QJ Qao Qa3 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yi0e {F}(s caller:state 64 F)q args hdr pl tmp oh st pad frontier:
mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "pl")pl ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->
YbY s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->
lreach(Seq YauM byte_tail)s q caller ->YJ q(strlit "build_mpt_indexed")args ->
exists pre,reached(Seq YauM byte_tail)s YM7 pre /\lreach YM7 pre q caller /\mapped pre /\
Ya pre(strlit "h")hdr /\Ya pre(strlit "pl")pl /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out(St & Pad & As & Ap & Bst & Bp)Fit Bt Bo Of Path C.
destruct(Ybi4 _ _ _ _ _ _ _ Path C eq_refl)as(b & Byte & More).
destruct(YDQ(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB & GlB & ByteMem).
rewrite ommers_hash_site in More;destruct(Ybi4 _ _ _ _ _ _ _ More C eq_refl)as(c & Hash & Rest).
pose proof(YP _ _ _ _ Byte M)as Mb;pose proof(YP _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(Yhv _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
assert(Pc:Ya c(strlit "pl")pl)by(unfold Ya;rewrite LocC,LocB;exact P).
destruct(Yh9L F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre & At & Lex & Mp & Hp & Pp & Mem).
exists pre;split.
- eapply Yn;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite <-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(Ybts b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)
ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QbNu.

Module QbWR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yi2h {F}(s caller:state 64 F)q args hdr si pl st pad:
mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hdr ->8<=w2n hdr ->
w2n hdr<=w2n Yy ->Ycw s hdr ->YbY s st pad YF ->
lreach YfU s q caller ->YJ q(strlit "build_mpt_indexed")args ->
exists pre,reached YfU s YM7 pre /\lreach YM7 pre q caller /\mapped pre /\
Ya pre(strlit "h")hdr /\Ya pre(strlit "pl")pl /\YaG(w2n hdr)(globals pre) /\Ycw pre hdr /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YksB s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)
as(u & ToU & Rest & Mu & H & P & G & Old & Room & Fit).
set(oh:=Yaa hdr(n2w 248))in *.
assert(Hu:Yo u oh)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YcJZ u caller(strlit "oh")YcSJ 32 oh q args Mu Hu Fit eq_refl Rest C)
as(d & ToD & Rd & Md & Ld & Memd & Gd & Second & Cap2).
set(tmp:=Yaa oh(n2w 32))in *.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcJZ d caller(strlit "tmp") (Seq YauM byte_tail)8 tmp q args Md Hd Cap2 eq_refl Rd C)
as(e & ToE & Re & Me & Le & Meme & Ge & Third & Cap3).
assert(He:Ya e(strlit "h")hdr)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:Ya e(strlit "pl")pl)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:YbY e st pad YF)by(unfold YbY;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(Yi0e e caller q args hdr pl tmp oh st pad YF Me He Pe Te Oe Ke
ltac:(pose proof(w2n_lt oh);lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Re C)
as(pre & ToPre & Lex & Mp & Hp & Pp & Same).
assert(At:reached YfU s YM7 pre)
by(eapply Yn;[exact ToU|];eapply Yn;[exact ToD|];eapply Yn;[exact ToE|exact ToPre]).
assert(W:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)
by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _(conj _ W))))))).
- eapply YcSC;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact At].
- apply(Yqm s pre hdr hdr Table(N.le_refl _));[| |exact W].
+ assert(Key:keeps_key(strlit "bs")Ydm YfU=true)by(vm_compute;reflexivity).
exact(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
+ rewrite(proj2 M),(proj2 Mp);reflexivity.
Qed.
End QbWR.

Module QbWS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import Qne QbI0 QaM QaJ QnH Qc2 Qbd QbCy Qd9.
Definition Ybb2 p:=forall F(s t:state 64 F)site args hdr,
mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaG(w2n hdr)(globals s) ->
lreach p s site t ->YJ site(strlit "build_mpt_indexed")args ->
exists u,reached p s Ybfv u /\lreach Ybfv u site t /\
Ya u(strlit "h")hdr /\YaG(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YhQ8:Ybb2 Ybfv.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma YhQ9 a v q off:YyK(strlit "h")a=Some off ->off<248 ->Ybb2 q ->Ybb2(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(Ybi4 _ _ _ _ _ _ _ E C eq_refl)as(z & W & Run).
destruct(Ybi _ _ _ _ W)as(L & G).
destruct(More F z t site args hdr(YP _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run C)as(u & At & End & Hu & Credit & Keep).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YdyU a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YhQ7 k sh e q:k<>strlit "h" ->Ybb2 q ->Ybb2(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> & _)|(r & u & Edge & Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply YwQ,Edge]).
inversion Edge;subst.
destruct(More F(set_var k val s)t site args hdr M(Yav s k val _ hdr Ne H)Fit Floor Run C)as(z & Site & End & Hz & Credit & Keep).
exists z;split;[eapply Yn;[exact At|exact Site]|auto 8].
Qed.
Lemma YhQ6 k n q:k<>strlit "h" ->n<dimword 64 ->Ybb2 q ->
Ybb2(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp & Hp & Low & Hi)E C.
destruct(YcJZ s t k q n hp site args M Hp Hi Small E C)
as(b & At & Run & Mb & L & Mem & G & Space & Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaG(w2n hdr)(globals b))by(exists(Yaa hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z & Site & End & Hz & Cz & Keep).
exists z;split;[eapply Yn;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma YhRa name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->Ybb2 q ->
Ybb2(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YEx(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp & Hp & Low & Hi)E C.
destruct(YcJZ s t(strlit name)_ n hp site args M Hp Hi ltac:(lia)E C)
as(b & At & Run & Mb & L & Mem & G & Space & Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(Ybi4 _ _ _ _ _ _ _ Run C eq_refl)as(z & Clear & Tail).
destruct(YNX b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yaa hp(n2w n)));lia)Clear)as(Lz & Gz & Same).
assert(Credit:YaG(w2n hdr)(globals z))by(exists(Yaa hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr(YP _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail C)as(u & Site & End & Hz & Cz & Keep).
exists u;split;[eapply Yn;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YjHm:Ybb2 YM7.
Proof.
unfold YM7,QdB.copy_tail;cbn[marked_tail prefix_target YfU Yh guestFn_payload_header body].
repeat first[exact YhQ8|eapply YhQ9;[reflexivity|vm_compute;reflexivity|]|apply YhQ7;[discriminate|]|
apply YhRa;[discriminate|vm_compute;reflexivity|]|apply YhQ6;[discriminate|vm_compute;reflexivity|]].
Qed.
End QbWS.

Module Qb8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Lemma YhQF {F} k sh name xs tail(s caller:state 64 F)site args:
name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->YJ site(strlit "build_mpt_indexed")args ->
exists b ls rt val fin,entry_call s name xs b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\
shape_of val=sh /\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u /\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(p & u & E & Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply YwQ,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem Yf6D {F}(s caller:state 64 F)q args hdr si pl st pad:
mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hdr ->8<=w2n hdr ->
w2n hdr<=w2n Yy ->Ycw s hdr ->YbY s st pad YF ->
lreach YfU s q caller ->YJ q(strlit "build_mpt_indexed")args ->
exists pre,reached YfU s indexed_transactions pre /\lreach indexed_transactions pre q caller /\mapped pre /\
Ya pre(strlit "pl")pl /\YaG(w2n hdr)(globals pre) /\Ycw pre hdr /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(Yi2h s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)
as(m & ToM & Rest & Mm & H & P & Floor & Tm & Old).
destruct(YjHm F m caller q args hdr Mm H
ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia)Floor Rest C)
as(en & ToEn & Ren & Hen & (base & Hb & Below & Fit) & Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(YhQF _ _(strlit "block_rlp_length")_ _ _ _ _ _ ltac:(discriminate)Ren C)
as(body0 & ls & rt & val & fin & (vs & A & Look & _) & Run & Shape & ToGuard & Guard).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(YdjW st0 fin base _ Me Hb Fit Run)as(Hf & Same)end.
destruct(Ybi4 _ _ _ _ _ _ _ Guard C eq_refl)as(pre & Pass & Sub).
apply YcTK in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in * end.
assert(Step:reached(Seq reject_size indexed_transactions)pre indexed_transactions pre).
{ destruct(Ybi4 _ _ _ _ _ _ _ Guard C eq_refl)as(z & Passed & _).
pose proof(YcTK _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached YfU s indexed_transactions pre).
{ eapply Yn;[exact ToM|];eapply Yn;[exact ToEn|];rewrite header_size_call.
eapply Yn;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj(YdyX s pre si pl M Si Obj At)(conj _(conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(Yqm s pre hdr hdr Table(N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")Ydm YfU=true)by(vm_compute;reflexivity).
exact(proj2(Yam _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
Qed.
End Qb8R.

Module QcgO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Local Example transaction_args_unique:
allcalls(strlit "build_mpt_indexed")Yv8=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma YiNv {F}(pre caller:state 64 F)site:
lreach indexed_transactions pre site caller ->YJ site(strlit "build_mpt_indexed")Yac0 ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Left|(u & _ & Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & E)|(p & s & Edge & _)];[exact E|inversion Edge].
- pose proof(Yfo _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem Yi2K {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:
mapped en ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->Yo en hdr ->
w2n hdr<=w2n Yy ->Ycw en hdr ->YbY en st pad YF ->
w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Yac0 ->
entry_call caller(strlit "build_mpt_indexed")Yac0(Yh guestFn_build_mpt_indexed)ls One ->
Ybok start caller Yac0.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site(vs & Args & Look & Tick).
destruct(Yf6D en caller site Yac0 hdr si pl st pad M Si Obj Ptr ltac:(lia)Cap Table Layout Lex Site)
as(pre & To & Sub & Mp & Pl & (mark & Hp & Grow & Limit) & T & Keep).
pose proof(YiNv pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:Yod pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold YpN in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YbsR hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(YkL(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(YkL(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yhm _ _ _ X)as(wx & ->);destruct(Yhm _ _ _ Y)as(wy & ->).
destruct(YJV _ _ _ _ X)as(px & Px & Ax);destruct(YJV _ _ _ _ Y)as(py & Py & Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold Yac0;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
Qed.
End QcgO.

Module Qa2T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Lemma YaKt {F} p q ds(s h:state 64 F)target:
follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->
exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b & u & D & E & Rest)Diff;injection D as <-;inversion E;subst;try congruence;eauto.
Qed.
Lemma Ye3a {F} k sh e p ds(s h:state 64 F)target:
follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->
exists v,eval s e=Some v /\follows_route ds p(set_var k v s)target h.
Proof. intros(b & u & D & E & Rest);injection D as <-;inversion E;subst;eauto. Qed.
Theorem YaBw {F}(s h:state 64 F)pl arr n:
code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->follows_route YdyS Yec s Yyk h ->
Yb6F h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YchV,YdyS in Path.
destruct(YaKt panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1 & Skip & P1);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ye3a _ _ _ _ _ _ _ _ P1)as(v & Read & P2).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(Ye3a _ _ _ _ _ _ _ _ P2)as(v & ReadN & P3).
destruct(Yhm _ _ _ ReadN)as(w & ->);pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
destruct(Ye3a _ _ _ _ _ _ _ _ P3)as(v & [= <-] & P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in * end.
destruct(YaKt _ _ _ _ _ _ P4 ltac:(discriminate))as(mid & Scan & Suffix).
assert(Args:Ya entry(strlit "txs")arr /\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(YeLS entry mid arr n Cap T Nn I Scan)as(Pos & Same).
destruct(YaKt _ _ _ _ _ _ Suffix ltac:(discriminate))as(last & End & [_ Eq]);rewrite evaluate_eqn in End;injection End as <-;subst h.
pose proof(Yf6 _(@YgZ F)YbhD eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybl(strlit "si")YbhD eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Theorem Ybf4 input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
exists hdr si pl arr n,
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\w2n YF<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st & Reach & Route).
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(YaOH input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold Yo in H;rewrite H in Hp;injection Hp as <-.
destruct(YaBw st h pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qa2T.

Module Qbv6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import SourceSemantics.
Import QcgO Qa2T Qgy Qch Qax Qfl QaU Qaf QG Qaj Qau Qac.
Local Definition YdyJ(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition YexJ(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YdyJ f|_=>false end.
Local Example header_origins:
forallb(YqF Ycoz YdyJ)(functions guestAst)=true /\
forallb(YaE(YhI Ycoz(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI Ycoz(fun _=>false))(fun _=>true)QG.entry_call=true /\
YeS YexJ QG.entry_call=[Yyk].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YaJe {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start YfU en ->
exists h ls rt,reached QG.entry_call start Yyk h /\
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]YfU ls rt /\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D & Ps & X & Sites).
destruct(Ygb Ycoz(fun _=>false)YdyJ D Ps _ start en _ C X eq_refl At eq_refl)
as(p & h & R & Edge & [Bad|(f & args & ls & rt & Name & Call & Enter & Eq)]);[discriminate|].
unfold YdyJ in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YexJ p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(Yc9 YexJ _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_ <-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem YgaL input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Yac0 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Yac0(Yh guestFn_build_mpt_indexed)ls One ->
Ybok start caller Yac0.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yb56 start en M(Yad _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(Ybf4 input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
eapply(Yi2K start _ caller site hdr si pl Yc3 Yc2 arr n ls);
first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
Qed.
End Qbv6.

Module QbyX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import SourceSemantics.
Import QcgO Qa2T Qgy Qch Qax Qfl QaU Qaf QG Qaj Qau Qac.
Import lemmas.
Import QaNP Qcgu Qal2 QcCQ QbFS Qgu QaP Qdf Qaf Qav Qcqp QbWl Qnf.
Local Opaque evaluate Yi guestAst.
Definition Y61:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem Yi2Q {F}(start s caller:state 64 F)site hdr n ls:
mapped s ->YaG(w2n hdr)(globals s) ->Ycw s hdr ->
eval s(YkL(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
lreach Yv8 s site caller ->YJ site(strlit "build_mpt_indexed")Y61 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y61(Yh guestFn_build_mpt_indexed)ls One ->
Ybok start caller Y61.
Proof.
intros M(base & Hb & Before & Cap)Table Count Bound Path Here(vs & Args & Look & Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & V & Rest)];[contradiction|].
change(eval s(YkL(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as <-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in *.
destruct(Ybi4 _ _ _ _ _ _ _ Rest Here eq_refl)as(u & Alloc & Tail).
assert(N:Ya en(strlit "nwd")(n2w n))by reflexivity.
destruct(YhpP en u base(n2w n) (proj1 M)Hb N Alloc)as(Gu & Lu & Mem & Limit & Room).
set(hp:=Yaa base((n2w n*n2w 16)+n2w 16)%w)in *.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by
(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(i & [= <-] & Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
change(lreach(Seq YaeR YKl)head site caller)in Phase.
destruct(Ybi4 _ _ _ _ _ _ _ Phase Here eq_refl)as(b & Loop & B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:Yo head hp)by(unfold head,Yo;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya head(strlit "nwd")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(YP _ _ _ _ Alloc M).
assert(Prefix:YbmG head base n 0(w2n hp))by(intros j J;lia).
destruct(YhpZ head b base hp 0 n Mh Hp Limit ltac:(lia)Array eq_refl Nn ltac:(lia)Bound Prefix Loop)
as(top & Ht & TRange & Filled & Keys & Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")Y61)YI2)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> & _)|[At|(z & _ & Suffix)]];[contradiction| |exact(False_rect _(Yfo _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_ & ->)|(p & st & Edge & _)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:Ya b(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybl(strlit "nwd")YaeR eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:Ycw b hdr).
{ apply(Yqm s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(YP _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold Y61 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold Y61;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(Yfjh b base top n Filled);[destruct Table as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia|lia].
Qed.
End QbyX.

Module QcDH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import Qa2T QbCp Qa33 QZ QbaK.
Import Qih.
Theorem YgaN input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->Yo h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->
Yho start si /\ w2n si+96<=w2n pl /\ exists rows count,YIM h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n YF<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\Yw9 start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(YaBw st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(_ & Mem & G & _ & _ & Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(YbsZ input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold Ya in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
unfold Yo in Ptr;rewrite G,Hp in Ptr;injection Ptr as <-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold YIM;rewrite Mem;split;[exact R|rewrite <-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as <-;rewrite F;lia]].
Qed.

Theorem Yjc6 input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->Yo h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->
exists rows count,YIM h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n YF<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\Yw9 start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(YgaN input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End QcDH.

Module QRn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import QgO QgQ Qgo Qfs QaM QcUx Qat Qnf Qf1 QcI QbO Qlb Qax QfQ.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma YjuZ sh args:literal32 sh args=true ->sh=One /\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32(mark:prog 64->bool)key(p:prog 64):bool:=
if mark p then false else match p with
|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q
|DecCall k sh f args q=>if(bool_decide(k=key /\f=strlit "alloc") &&literal32 sh args)%bool
then byte_spine_slot mark key q else reaches_alloc32 mark key q
|_=>false end.
Lemma YhBn {F} mark target(pre:state 64 F)p s root(start:state 64 F)key low:
caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->
reached root start p s ->mapped start ->
(forall q t,reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->YaG low(globals t)) ->
exists dst,Ya pre key dst /\low<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_ && _)%bool eqn:B in Test.
+ apply andb_true_iff in B as(Name & Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply YjuZ in Lit as(-> & ->).
destruct(Floor q s At)as(dst & Hp & Low & Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YpR s _ _ pc ls rt _ _ _[ValWord(n2w 32)] (proj1 Ms)Yet H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(YdK en mid(n2w 32)v(proj1 Ms)eq_refl H1)
as(ptr & Ptr & Room & Limit & -> & Mem & G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists dst;split;[unfold Ya;rewrite(Yfyl _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(Yaa dst(n2w 32)))in Room;lia.
+ eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma Yi2N {F}(en pre:state 64 F)hdr:
mapped en ->Yo en hdr ->w2n hdr<=w2n Yy ->reached YfU en QgH.indexed_transactions pre ->
exists dst,Ya pre(strlit "txr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed & Spine).
pose proof(YSE YaMk Yane Closed YfU Spine en pre _(proj1 M)Site eq_refl)as Path.
assert(Test:reaches_alloc32 YaMk(strlit "txr")YfU=true)by(vm_compute;reflexivity).
apply(YhBn _ _ _ _ _ _ en _ _ Path Test(reached_root _ _)M).
intros q t At;destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(Ym0 YfU en(w2n hdr) (proj1 M)_ YddA(proj2(proj2 tx_root_steps))Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(YaT _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End QRn.

Module Qdl1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import SourceSemantics.
Import QcgO Qa2T Qgy Qch Qax Qfl QaU Qaf QG Qaj Qau Qac.
Import QcDn QcqK QbaK QbWs Qbjs QboO QfV Qdw QfO Qa0 QbmS QbmU Qa35 QbFS QRn Qai Qag Qc0 Qav.
Local Opaque evaluate Yi guestAst.
Theorem YlAE input ctxt s0 k pre b hdr dst arr(n:N)mark lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")Yac0,pre)=(None,b) ->
YaG(w2n hdr)(globals pre) ->Ycw pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->
Yo pre mark ->eval pre(YkL(strlit "pl")32)=Some(ValWord arr) ->eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->Yw9 start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yw9 start hdr slot ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->YIM pre slot first second ->lower<=clock b ->
YaG(w2n hdr)(globals b) /\locals b=locals pre /\Ycw b hdr /\YIM b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
split;[exact(Yb05 pre b Yac0(w2n hdr)C Floor Call)|].
split;[exact(Yhv _ _ _ _ Call)|].
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8 pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y7W entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Yd3h input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(YcET input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YezQ input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qdl1.

Module Qdl2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import SourceSemantics.
Import QcgO Qa2T Qgy Qch Qax Qfl QaU Qaf QG Qaj Qau Qac.
Import lemmas.
Import QbyX QcDH Qdl1 QRn Qbv6 QbaK QdC QcB Qai Qav Qc0 Qnf.
Local Opaque evaluate Yi guestAst.
Import QdP.
Theorem Yi2R input ctxt s0 k en caller site hdr si pl arr n rows count ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YfU en ->
Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->
w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->
YIM en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n YF<=w2n(pl+n2w 48)%w ->
w2n(pl+n2w 48)%w+16<=w2n hdr ->Yw9 start hdr(pl+n2w 48)%w ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Y61 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Y61(Yh guestFn_build_mpt_indexed)ls One ->
Ya caller(strlit "nwd")count /\ Ybok start caller Y61.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(Yad _ _ _ D)as Base.
destruct(YhG start M Base(YhK _(proj1 M)Sites))as[Prior Saved].
destruct(Yf6D en caller site Y61 hdr si pl _ _ Me Si Obj Hp ltac:(lia)Cap Tbl
(Yb56 start en M Base ToEn)R Here)
as(pre & To & Sub & Mp & Pl & (mark & Hm & Grow & Limit) & T & Keep).
destruct(Yi2N en pre hdr Me Hp Cap To)as(dst & Dest & Low & End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> & _)|[Left|(post & Call & Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> & _)|(p & st & Edge & _)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:Yod pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold YpN in *.
destruct(Ord ltac:(lia))as(L & _);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YbsR hdr mark ptr len Grow Range)Nz))). }
assert(P:YIM pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]]. }
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & bindings & rt & val & mid & Args & _).
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(YkL(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(YkL(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yhm _ _ _ X)as(wx & ->);destruct(Yhm _ _ _ Y)as(wy & ->).
destruct(YJV _ _ _ _ X)as(px & Px & Ax);destruct(YJV _ _ _ _ Y)as(py & Py & Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(YlAE input ctxt s0 k pre post hdr dst arr n mark 0(pl+n2w 48)%w rows count D
(Yn _ _ _ _ _ _ ToEn To)Call ltac:(exists mark;auto)T Dest Low End Hm X Y(fun J=>proj2(Ord J))Bound ltac:(lia)Vpre Prior Saved Order Front Fit P(N.le_0_l _))
as(Floor & Loc & Tp & [_ Cnt]).
assert(Seen:eval post(YkL(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(w & Read & _)];[contradiction|].
change(eval post(YkL(strlit "pl")56)=Some w)in Read.
destruct(Yhm _ _ _ Read)as(sw & ->);destruct(YJV _ _ _ _ Read)as(p & Pp & Cell).
unfold Ya in Pp;rewrite Loc,Pl in Pp;injection Pp as <-.
unfold Yj in Cell;rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as <-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(v & V & Rest)];[contradiction|].
change(eval post(YkL(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as <-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YiQ(strlit "nwd")body st site caller eq_refl Rest)end;reflexivity. }
apply(Yi2Q start post caller site hdr(w2n count)ls(YP _ _ _ _ Call Mp)Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End Qdl2.
