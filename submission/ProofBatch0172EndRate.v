From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0102 ProofBatch0103 ProofBatch0127 ProofBatch0130 ProofBatch0145 ProofBatch0171.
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
From Candidate Require Import ProofBatch0172Heap.

Module AlignedWalk.
Import QlP QnM QaYD QaYC Qa3 QT QU Qac QQ Qaj QdC QcB Qgi Qgl Qhn QbK Qaa Qbj Qa5 Qcz QG QN Qap QJ.
Import Qaf SourceAllocation Classical ZArith option words alignment finite_map alist Base list extra alignment SourceSemantics Lia Qjw Qlg Qaa QT QN QQ Qaj QdC QcB.
Import Qaw Qbj QbK QJ QG QnM Submission Ast GasLimit Challenge SourceSemantics NatE SubmissionModel Observations ffi Base Classical words lemmas finite_map string mlstring asm panLang.
Import panSem panProps Ast QT QU QN QbN Qdz QaY Qat Qaw QcE Qik QQ Qe5 QpH Qae alist QpH Qat QaC QDd QJ QU.
Import Qdz QaP QbN QaY Qh2 Qaf QhB Qkn Qb3 QmR QmY QQ Qay Qdt QaH Qhw Qdx QdG Qib Qdn Qb6 QbP Qml QxP.
Import Qjs QG Qgi Qgl Qqf QaUV QlP Qnj Qaj QhM panSem Qae Qat QN QU QeS QmZ QbP QQ QT QaC Qll Qjs QJ.
Import QhB QmY Qkn Qay Qb3 Qh2 QbmJ QG Qa88 Qaf QaM Qp9 Qb2e QlP Qayf Qaw Qm1 Qhj QaP panProps QbN Qdz Qap QfI.
Import QaY Qa0 Qjs Qd3 Qlt Qa7 Parameters Qoe ProtectedGlobal QlP Qe5 Qa2 QiC Qaw QLz QcR1 QaUV Qayf Qm1 QaYC QdgQ Qcw Qf2 QcE.
Import QzC QGk Qa0K.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QcR2.
Definition rate:N:=9500000000000.
Lemma paired:walk_row+push_row+8<=8*rate.
Proof. exact(proj1 QcR2.rate_checked). Qed.
(* Only the last, interrupted row needs to be paid in full on failure. *)
Lemma reserve:walk_row+(4+push_row)*QlP.YaKK<=rate*depth.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Local Opaque walk_row push_row rate YjV Yj0.
Lemma heap_multiple {F}(s:state 64 F):Y7 s -> room s mod 8=1.
Proof.
intros(hp & fp & sp & (Hp & _) & _ & Upper & _ & _ & _ & Al & _).
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n hp<=2952790016)in Upper.
unfold room,lift,YwO;rewrite Hp;cbn[ValWord].
change(w2n Yy)with 2952790016;rewrite(proj2(N.leb_le _ _)Upper).
rewrite(proj2(N.ltb_ge 2952790016 (2952790016-w2n hp))ltac:(lia)).
change depth with 2000000.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate))as Div.
rewrite Al in Div;lia.
Qed.
Lemma aligned_pop {F}(s t:state 64 F):Y7 s ->Y7 t ->room t+2<=room s ->room t+8<=room s.
Proof. intros X Y D;pose proof(heap_multiple _ X);pose proof(heap_multiple _ Y);lia. Qed.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:Ya7p root start.
Hypothesis Sites:Ya6h root start.
Definition pending:=4+push_row.
Lemma interrupted (s:state 64 F) sp frames:YmP s sp frames ->
 walk_row+pending*N.of_nat(List.length frames)<=rate*room s.
Proof.
intro P;pose proof(QlP.Ycuy _ _ _ P)as[_ B];unfold QlP.walk_rank in B.
unfold pending;refine(N.le_trans _ _ _ _ (N.le_trans _ _ _ reserve _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- apply N.mul_le_mono_l;unfold room;lia.
Qed.
Lemma walk_total:forall c(s t:state 64 F)sp frames k r,clock s=c ->
 reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->YmP s sp frames ->
 evaluate(While YjV Yj0,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While YjV Yj0)s=Some k ->
 k+Qa0K.left rate r t+pending*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof paired as Rt.
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k r Ck Here M Ar Packed E Nt W.
pose proof(interrupted _ _ _ Packed)as Last.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s YjV)as[[[v]|fs|nm fs]|]eqn:G;
 try solve[injection W as <-;injection E as <- _;cbn[Qa0K.left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);
  injection W as <-;injection E as <- <-;cbn[Qa0K.left List.length];rewrite ?N.mul_0_r;lia. }
destruct(clock s=?0)eqn:K;[injection E as <- _;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Yj0,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaQ YI Yj0(dec_clock s))as[j J].
rewrite <-?Ybn,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ pose proof(straight_sound Yj0 P3 _ _ _ B)as Bad.
  destruct res;cbn[Yaw8]in Bad;try contradiction;injection E as <- <-;try contradiction;
  pose proof(walk_row_work F (dec_clock s) _ u j M B Nt J)as Row;
  assert(Kj:k=4+(j+0))by(cbn[YmW option_map Ylp Yto YCC]in W;congruence);
  cbn[Qa0K.left];lia. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next & after & New & Move).
cbn[YmW]in W;destruct(YaQ YI(While YjV Yj0)u)as[h H];rewrite H in W.
assert(Next:reached root start(While YjV Yj0)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite <-Ck;lia. }
pose proof(YbSj(dec_clock s)u None M Ar B Logic.I)as Au.
pose proof(IH _ Lt u t next after h r eq_refl Next(YP _ _ _ _ B M)Au New E Nt H)as Rest.
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Ylp Yto YCC]in W;congruence);rewrite Kq.
unfold pending in Rest|-*.
destruct Move as[((new & ->) & J1 & R1)|(-> & J1 & R1)].
- cbn[List.length]in Rest|-*;rewrite !Nat2N.inj_succ in Rest|-*;nia.
- pose proof(aligned_pop _ _ Ar Au R1);cbn[List.length];rewrite Nat2N.inj_succ;nia.
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->YmP s q[q] ->
pays rate s(While YjV Yj0)4.
Proof.
intros Here M Ar Packed r t k E Nt W.
pose proof(walk_total _ s t q[q]k r eq_refl Here M Ar Packed E Nt W);lia.
Qed.
End Loop.
End AlignedWalk.

Module AlignedRoot.
Import QlP Qkq QnM QaYD Qa3 QT QU Qac QQ Qaj QdC QcB Qgi Qgl Qhn QbK Qaa Qbj Qa5 Qcz QG QN Qap QJ.
Import Qaf SourceAllocation Classical ZArith option words alignment finite_map alist Base list extra alignment SourceSemantics Lia Qjw Qlg Qaa QT QN QQ Qaj QdC QcB.
Import Qaw Qbj QbK QJ QG Qkq QnM Submission Ast GasLimit Challenge SourceSemantics NatE SubmissionModel Observations ffi Base Classical words lemmas finite_map string mlstring asm.
Import panLang panSem panProps Ast QT QU QN QbN Qdz QaY Qat Qaw QcE Qik QQ Qe5 QpH Qae alist QpH Qat QaC QDd QJ.
Import QU Qdz QaP QbN QaY Qh2 Qay0 Qaf Qkn Qb3 QmR QmY QQ Qay Qdt QaH Qhw Qdx QdG Qib Qdn Qb6 QaEq QbP.
Import Qml QxP Qjs QG Qgi Qgl Qqf QaUV QlP Qnj Qaj QhM panSem Qae Qat QN QU QeS QmZ QbP QQ QT QaC Qll.
Import Qjs QJ QmY Qkn Qay Qb3 Qh2 QbmJ QG Qa88 Qaf QaM Qp9 Qb2e QbyV QlP Qoh Qaw Qhj QaP panProps QbN Qdz Qap.
Import QfI QaY Qa0 Qjs Qd3 Qlt Qjl Qa7 Parameters Qoe ProtectedGlobal QlP Qe5 Qa2 QiC Qaw QLz QaUV QbyV Qoh QaEq Qcw QcE QzC.
Import QvI QzL QcR2 Qa0K.
Open Scope N_scope.
Local Opaque evaluate.
Import QdgR AlignedWalk.
Local Opaque Yi source_work.
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid /\
heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid /\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid /\
heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid /\tail_price=1+(4+(tail_price-5)) /\0<fill_paid /\0<rlp_paid /\0<hash_paid /\0<root_paid.
Proof.
split;[vm_cast_no_check(eq_refl(Some(tail_price-5)))|].
split;[vm_cast_no_check(eq_refl(Some fill_paid))|].
split;[vm_cast_no_check(eq_refl(Some rlp_paid))|].
split;[vm_cast_no_check(eq_refl(Some hash_paid))|].
split;[vm_cast_no_check(eq_refl(Some root_paid))|].
split;[vm_cast_no_check(eq_refl tail_price)|].
repeat split;apply N.ltb_lt;vm_cast_no_check(eq_refl true).
Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YKD,tail_price)].
Proof. vm_cast_no_check(eq_refl [(YKD,tail_price)]). Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as <-.
rewrite D in Df;injection Df as _ -> _;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Yb9 _ _ _(YaI _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env & Map & Arena & Sites & Protect & Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in *.
destruct quotes_checked as(Q0 & Q1 & Q2 & Q3 & Q4 & Tp & _);destruct bodies_named as(D1 & D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YKD tail_price).
{ intros s R M;destruct(YeBE start s Map Arena R)as(Ar & q & Packed);rewrite tail_shape in R |- *;rewrite Tp.
apply pays_seq;[exact(AlignedWalk.walk_pays QG.entry_call start Protect Sites s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YP _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as <- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ YbXj P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End AlignedRoot.

Module EndDigest.
Import Base Classical words lemmas finite_map string mlstring asm panLang panSem panProps Ast QT QU QN QbN Qdz QaY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat Qaw QcE Qik QQ Qe5 QpH Qae alist Qkk QpH Qat QaC QJ QU Qdz QaP QbN QaY Qh2 Qaf Qkn Qb3 QmR.
Import QQ Qay Qdt QaH Qhw Qdx QdG Qib Qdn Qb6 QaEq QbP Qml QxP Qjs QG Qgi Qgl Qqf QmQ QaUV Qnj Qaj QhM.
Open Scope N_scope.
Import QLz.
Definition bottom:=[(strlit "_node_rlp_fill",QcR1.fill_price)].
Definition quoted table body:=match Yl0(over table)2 body with Some n=>n|None=>0 end.
Definition enc:=Eval vm_compute in quoted bottom(Yh guestFn_node_rlp).
Definition encs:=[(strlit "node_rlp",enc)].
Definition digest:=Eval vm_compute in quoted(encs++bottom)(Yh guestFn_node_hash).
Definition hashes:=(strlit "node_hash",digest)::encs.
Definition price:=Eval vm_compute in quoted(hashes++bottom)(Yh guestFn_mpt_root).
Definition tops:=(strlit "mpt_root",price)::hashes.
Lemma layers:layered tops bottom=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma named:over(tops++bottom)(strlit "mpt_root")=Some price.
Proof. vm_cast_no_check(eq_refl(Some price)). Qed.
Lemma environment:Y0V(tops++bottom).
Proof.
refine(YbJb bottom _ _ layers).
exact(YMY _ _ _ _ _ _ YcMK YbXj QcR1.fill_covered).
Qed.
Theorem covered:Yjj YbKp price.
Proof. refine(Yb9 _ _ _ environment);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ YcNC named). Qed.
End EndDigest.

Module BloomPush.
Import Base Classical words lemmas finite_map extra string mlstring asm panLang panSem panProps Ast QN QT QU Qak QY QaF QaJ Qkr Qa7 Qqq QQ.
Import Qad Qae QZ QfB Qat QaC QLD QaL alignment list Qqq Qat QQ Qad Qae QZ QaC lemmas Base Classical words finite_map string mlstring.
Import panLang panSem panProps Ast SourceSemantics Qaf Qaj Qcw QQc QdP Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa QdC QcB Qae Qad.
Import QeS Qat QRn Qch Qax QaJ QaF Qak QY QgF Qah QZ QaL Qb0 Qam Qab Qei QOM QcG Qct QPw QOi QNy QaM.
Import Qac QSt Qtr QEY Qbd QOl QLD QfB QOq Qqq QQh QM6 QaI Qdu QaC Qol QaY QcJ QbN QNt QIY QW3 QdRX QbkR.
Import Qa0x Qiu Qak QaF QaJ Qdu Qat QaC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YbZX {F}(Good:word 64->Prop)(s:state 64 F)(d:word 64)(n:N):=
forall i,i<n ->exists w,Yj s d(8*i)=Word w /\Good w.
(* At a growth the next array begins beyond the entire old backing.
   Index the lower bound by the header, so it survives unrelated writes. *)
Definition funded_array (l d:word 64)c:=exists bytes,
 HeapBloom.backing c bytes /\w2n l+24+bytes<=w2n d+8*c.
Lemma fresh_array l d:w2n l+24<=w2n d -> funded_array l d 16.
Proof. intro H;exists 128;split;[constructor|lia]. Qed.
Definition Ycrq {F}(Good:word 64->Prop)(s:state 64 F)(l:word 64):=exists hp d n c,
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\YfF s l d n c /\0<c /\n<=c /\
w2n l+24<=w2n d /\w2n d+8*c<=w2n hp /\((n=0 \/aligned 3 d) /\funded_array l d c) /\YbZX Good s d n.
Lemma YleB(base:word 64)n:w2n base+n*8<dimword 64 ->aligned 3(base+n2w n*n2w 8)%w ->aligned 3 base.
Proof.
intros Fit A;apply aligned_w2n in A;apply aligned_w2n.
rewrite word_mul_n2w,Yq in A by exact Fit.
change(2^3)with 8 in *;rewrite N.Div0.mod_add in A;exact A.
Qed.
Theorem YklB {F}(s z t:state 64 F)(Good:word 64->Prop)l key e rv value:
mapped s ->Ycrq Good s l ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->Good value ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
Ycrq Good t l.
Proof.
intros M(hp & data & n & cap & Heap & AlH & Limit & Words & Pos & Size & Header & End & (AlD & Budget) & Rows)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
destruct(YbiO(YR9 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier & Gain).
assert(Old:forall i,i<n ->Yj z(if n<?cap then data else hp)(8*i)=Yj s data(8*i)).
{ intros i I;destruct(n<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w n:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(Ycbj(YR9 s l)z l data(n2w n) (n2w cap) (n2w 8)rv eq_refl eq_refl B Len K Lt Run)as(_ & _ & Keep).
unfold Yj;rewrite Keep;[reflexivity|].
intro Clash;apply(f_equal w2n)in Clash;pose proof(w2n_lt hp);rewrite !Yq in Clash by lia;lia.
- apply N.ltb_ge in Room;assert(Eq:cap=n)by lia;subst cap.
destruct AlD as[Z|AlD];[lia|].
rewrite(N.mul_comm 8 i).
refine(YiTG(YR9 s l)z l hp n rv M Heap Limit Fit eq_refl eq_refl Len K data B AlD AlH(or_introl End)_ _ Pos Run i I);pose proof(w2n_lt hp);lia. }
destruct(YbMN s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> & New & Span).
intros writer Val Gv Write.
destruct(YbE writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(Dom & At & Keep).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
set(stop:=if n<?cap then hp else Yaa hp(n2w(8*cap*2)))in *.
assert(AlSlot:aligned 3(base+n2w n*n2w 8)%w).
{ apply Yb3p;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dz.
change(memaddrs writer)with(memaddrs z)in Dom;rewrite Dz in Dom.
change(memaddrs(YR9 s l))with(memaddrs s)in Dom;rewrite(proj2 M)in Dom;exact Dom. }
assert(AlStop:aligned 3 stop)by(unfold stop;destruct(n<?cap);[exact AlH|exact(Ymq _ _)]).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n stop /\w2n stop<=w2n Yy).
{ unfold base,capacity,stop in *;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End' & Lim').
pose proof(w2n_lt stop).
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by lia;reflexivity).
exists stop,base,(n+1),capacity;split.
{ unfold Yo;rewrite(proj2(Ybi _ _ _ _ Write));exact Frontier. }
split;[exact AlStop|split;[exact Lim'|split]].
{ destruct New as(B' & N' & K');unfold YfF,Yj in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia. }
split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[exact End'|split]]]].
{ split;[right;apply(YleB base n);[lia|exact AlSlot]|].
  unfold base,capacity;destruct(n<?cap);[exact Budget|].
  destruct Budget as(bytes & Built & Space).
  exists(bytes+16*cap);split;[exact(HeapBloom.doubled_array _ _ Built)|lia]. }
intros i I;destruct(N.eq_dec i n)as[->|Ne].
- exists value;split;[|exact Gv].
unfold Yj;rewrite<-At;f_equal;rewrite word_mul_n2w,N.mul_comm;reflexivity.
- destruct(Rows i ltac:(lia))as(w & Cell & G);exists w;split;[|exact G].
rewrite<-Cell,<-(Old i ltac:(lia));unfold Yj;apply Keep.
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by lia;lia.
Qed.
Lemma Yjv6 {F}(s:state 64 F)e p w:eval s e=Some(ValWord p) ->eval s(panLang.Load One e)=Some(ValWord w) ->memory s p=Word w.
Proof.
intros E R;cbn[eval]in R;rewrite E in R;cbn[ValWord mem_load mem_load_f is_wf_shape]in R.
destruct(classical_dec _)in R;[|discriminate R];injection R as R;destruct(memory s p);congruence.
Qed.
Section Loop.
Context {F:Type}(Good:word 64->Prop)(P:footprint)(s0:state 64 F)(bo l lp:word 64)(c0:N).
Let Kept_word:=fun a:word 64=>P a \/Qbmf.Yql a.
Hypothesis Source:forall i,i<c0 ->Kept_word(lp+n2w(i*8))%w /\exists w,Yj s0 lp(i*8)=Word w /\Good w.
Hypothesis Small:c0<4611686018427387904.
Hypothesis Cell:P(bo+n2w 40)%w.
Definition loop_inv(u:state 64 F):=mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yaj u bo 40 l /\YC1 u l P /\(forall a,Kept_word a ->memory u a=memory s0 a) /\Ycrq Good u l /\
Ya u(strlit "lp")lp /\Ya u(strlit "nl")(n2w c0) /\exists j,j<=c0 /\Ya u(strlit "i")(n2w j).
Lemma loop_row u t w:loop_inv u ->eval u(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))=Some(ValWord w) ->w<>n2w 0 ->
evaluate(YwG,u)=(None,t) ->loop_inv t.
Proof.
intros(M & Bo & Slot & Live & Old & State & Lp & Nl & j & Jc & Ij)Test Nz Run.
assert(Lt:j<c0).
{ pose proof(YctD u _ _ _ _ _ Ij Nl Test Nz)as L.
rewrite small_less,!w2n_n2w,!N.mod_small in L by(rewrite ?w2n_n2w,?N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply N.ltb_lt in L;exact L. }
destruct(YbM2 u t bo l P M Bo Slot Live Run)as(LiveT & Kept0).
assert(Kept:forall a,Kept_word a ->memory t a=memory u a).
{ intros a[A|A];[exact(Kept0 a A)|exact(Qbmf.YgKW u t bo l P a M Bo Slot Live Run A)]. }
assert(Locals:forall k,Qcw.keeps_local k YwG=true ->FLOOKUP(locals t)k=FLOOKUP(locals u)k)
by(intros k K;exact(Qcw.YeV k(YwG,u)K _ _ Run(or_introl eq_refl))).
pose proof(YP _ _ _ _ Run M)as Mt.
assert(BoT:FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yao _ _(proj1 block_output_name_checked) (_,u) (proj1 M) (eq_refl:keeps_key(strlit "bo")YnH YwG=true)_ _ Run);exact Bo. }
assert(SlotT:Yaj t bo 40 l).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj;rewrite Kept by(left;exact Cell);exact(proj2 Slot)]. }
assert(LpT:Ya t(strlit "lp")lp)by(unfold Ya;rewrite Locals by(vm_cast_no_check(eq_refl true));exact Lp).
assert(NlT:Ya t(strlit "nl")(n2w c0))by(unfold Ya;rewrite Locals by(vm_cast_no_check(eq_refl true));exact Nl).
enough(Ycrq Good t l /\Ya t(strlit "i")(n2w(j+1)))as(StateT & It).
{ split;[exact Mt|split;[exact BoT|split;[exact SlotT|split;[exact LiveT|split;[intros a A;rewrite Kept by exact A;exact(Old a A)|
split;[exact StateT|split;[exact LpT|split;[exact NlT|exists(j+1);split;[lia|exact It]]]]]]]]]. }
clear Locals LpT NlT SlotT BoT Mt LiveT Kept Kept0.
destruct Slot as(Dom & Ptr).
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & x & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call u(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & Step).
destruct(Yuk _ _ _ _ Store)as(v & Val).
destruct(Yhm _ _ _ Val)as[r ->].
destruct(YaxN false u pc ls rt(proj1 M)Enter)as(actual & Operand & -> & Eq).
pose proof(YNt u _ _ _(Ydy u _ _ _ Bo)Dom Ptr)as Read.
change(eval u(Ya7(strlit "bo")(YR8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
set(writer:=set_var(YM8 false)rv(set_locals(locals u)z))in *.
assert(Lw:Ya writer(strlit "lp")lp)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lp).
assert(Iw:Ya writer(strlit "i")(n2w j))by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ij).
assert(Addr:eval writer(YaIh(strlit "lp"))=Some(ValWord(lp+n2w(j*8))%w)).
{ exact(YbgW writer _ _ _ Lw Iw). }
pose proof(Yjv6 writer _ _ r Addr Val)as Here.
destruct(Source j Lt)as(Pj & g & Cg & Gg).
assert(Gr:Good r).
{ enough(E:Word r=(Word g:word_lab 64))by(injection E as ->;exact Gg).
rewrite<-Here,<-Cg;change(memory writer)with(memory z);unfold Yj;rewrite<-(Old _ Pj).
destruct Live as(hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:YaDO u l Kept_word).
{ apply(YaWR u l data hp n cap Kept_word M Heap Limit Fit Size B Len K).
- intros Spare a[A|A][E|E];[destruct(Sep a A)as(_ & Head & Buffer)|destruct(Sep a A)as(_ & Head & Buffer)|unfold Qbmf.Yql in A..];apply(f_equal w2n)in E.
+ rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a[A|A][(off & In & E)|(Over & Up)].
+ destruct(Sep a A)as(Low & Head & _).
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ destruct(Sep a A)as(Low & Head & _);lia.
+ unfold Qbmf.Yql in A;destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
+ unfold Qbmf.Yql in A;lia. }
destruct(Protected z rv Call)as(slot & _ & Other);exact(proj2(Other _ Pj)). }
pose proof(YklB u z mid Good l(YM8 false)(YakO false)rv r M State Call Val Gr Store)as After.
destruct(YcU _ _ _ _ Step)as(value & Inc & ->).
split;[exact After|].
assert(Im:Ya mid(strlit "i")(n2w j))by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Store));exact Iw).
pose proof(Ybc mid(strlit "i")_(n2w 1)Im)as V.
rewrite V in Inc;injection Inc as <-.
rewrite word_add_n2w;unfold Ya,YcP;cbn[set_locals set_var locals res_var].
destruct(FLOOKUP(locals u)(YM8 false));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM].
all:reflexivity.
Qed.
Theorem YkqC s t:loop_inv s ->evaluate(YtP,s)=(None,t) ->loop_inv t.
Proof.
intros I Run.
refine(proj1(YbHD loop_inv _ YwG eq_refl _ _ _ s t I Run)).
- intros u A;exact A.
- reflexivity.
- intros u z w A;exact(loop_row u z w A).
Qed.
End Loop.
End BloomPush.

Module BloomLoop.
Import Qar Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah QU Qan.
Import Qaj QQ Qab Qaf QJ Qnu Qaa QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qnt Qar Qae Qnu Q9H Qag Qig Qac Qao Qqa QaI Qf1 QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ Qdg Qac QaJ Qax.
Import Qzn QU7 QNt QOq QTt QU6 QaM Qkg QW3 QIY QfB QaC QaY QbEd Qct QXw Qbmf Qatg QbUz QaaG QaNF Qbg QYn QaOi.
Import BloomPush.
Local Opaque evaluate guestAst Yi.
Definition rows_state {F}(Good:word 64->Prop)(s:state 64 F)(raw stb:word 64):=Ycrq Good s raw /\
forall d n c d2 n2 c2,YfF s raw d n c ->YfF s stb d2 n2 c2 ->8*c<=w2n Yy ->8*c2<=w2n Yy ->
YS d(8*c)d2(8*c2).
Lemma YfzS(c c1:N):(n2w c:word 64)=n2w c1 ->8*c<=w2n Yy ->8*c1<=w2n Yy ->c=c1.
Proof.
intros E A B;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E;[exact E|..];
change(w2n Yy)with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YbmO {F}(s:state 64 F)l d n c d1 n1 c1:YfF s l d n c ->YfF s l d1 n1 c1 ->
8*c<=w2n Yy ->8*c1<=w2n Yy ->d=d1 /\c=c1.
Proof.
intros(A & _ & B)(A1 & _ & B1)Lc Lc1;rewrite A in A1;rewrite B in B1.
split;[congruence|exact(YfzS c c1 ltac:(congruence)Lc Lc1)].
Qed.
Lemma YjJX {F}(f g l d0:word 64)c0(s:state 64 F):w2n g<=w2n f ->Y4J f l d0 c0 s ->Y4J g l d0 c0 s.
Proof.
intros L(hp & d & n & c & H & Sp & W & A & B & C & E & G & P);exists hp,d,n,c.
split;[exact H|split;[lia|split;[exact W|split;[exact A|split;[exact B|split;[exact C|split;[exact E|split;[exact G|]]]]]]]].
destruct P as[P|P];[left;exact P|right;lia].
Qed.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YAD bo rcs j).
Local Abbreviation Inv0:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation YiZ:=(QaaG.YiZ bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log YiZ).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first YiZ caller).
Hypothesis Free:YN7 O item bs arr tx msg YiZ.
Hypothesis Facts:QaaG.Yayd O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Hypothesis Headers:YS raw 24 sd(8*sc).
Hypothesis Apart:YS rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:YbZX Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->Steady0(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\funded_array raw rd rc.
Definition Yg8X(z:S):=exists hz lp c0,Yo z hz /\Ya z(strlit "lp")lp /\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\
c0<=4294967296 /\forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(w2n a+8<=w2n hz /\outside YiZ a \/Yql a) /\
exists w,Yj z lp(i*8)=Word w /\Good w.
Definition vectors_after(z w:S):=exists hz,Yo z hz /\
(Y4J hz raw rd rc w /\Y4J hz stb sd sc w) /\YjF(YRx(w2n hz))w /\
(forall k,List.In k(strlit "bs"::strlit "ts"::YZR) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z /\be w=be z /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hz ->outside YiZ a ->memory w a=memory z a.
Theorem YkWB z t:Yg8X z ->Inv0 z ->reached YbZ caller Yti z ->evaluate(Yti,z)=(None,t) ->
exists w u,rows_state Good w raw stb /\vectors_after z w /\reached YbZ caller YBF w /\Carry w /\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(YBF,w)=(None,u) /\
Yx t=Yx u /\memaddrs t=memaddrs u /\be t=be u /\
(forall q y,reached Yti z q y ->YVp q=true ->reached YBF w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Source Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
destruct(Yaml O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp & H & Al & Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached YbZ caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YaVs YbZ p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
assert(Oct:forall o,List.In o[0;8;16] ->o<=16)by(intros o Io;cbn in Io;clear -Io;intuition lia).
destruct(Ybzi[strlit "out"]store_leaf YsL(fun f _=>YaWL f)Yti z
(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))
ltac:(intros s0 t0 D _ _ L(E & G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])
ltac:(intros p s0 t0 Lf _(E & G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybi _ _ _ _ Ev));exact E|rewrite(proj2(Ybi _ _ _ _ Ev));exact G])
ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E & G)Enter Ev;split;[exact E|exact(eq_trans(Ya5S u0 t0 f args b ls rt v(YN _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])
Yti stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x & t1 & Path & (Out & Ptr) & Push & D1 & D2 & D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YtP,z)=(None,?m),B:caller_path _ _ _ YEr ?m |- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YP _ _ _ _ Loop Mz)as M1.
set(P1:=fun a=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(raw+n2w o)%w)).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);pose proof(Oct o Io);lia. }
assert(HeadRaw:forall o,List.In o[0;8;16] ->w2n(raw+n2w o)%w=w2n raw+o).
{ intros o Io;destruct Raw as(_ & _ & _ & _ & _ & Hd & _);rewrite Yq;[reflexivity|].
pose proof(w2n_lt rd);pose proof(Oct o Io);lia. }
assert(Below:forall b len,YiZ b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(Yc7 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:YiZ raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:YiZ rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:YiZ stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:YiZ sd(8*sc))by(right;right;right;split;reflexivity).
destruct(QaaG.Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YS in Hdr,Data;pose proof(Oct o Io);lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
destruct(YbwR z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_ & Keep1).
assert(Start:forall l d count cap off,YfF z l d count cap ->0<cap ->count<=cap ->w2n l+24<=w2n d ->YiZ d(8*cap) ->off=0 ->Y4J hp l d cap z).
{ intros l d count cap off V Pos0 Size0 Hd0 Rd _;pose proof(Below _ _ Rd).
exists hp,d,count,cap;split;[exact H|split;[lia|split;[exact V|split;[exact Pos0|split;[exact Size0|split;[lia|split;[exact Hd0|split;[lia|left;auto]]]]]]]]. }
assert(Wz:forall l d count cap,YfF caller l d count cap ->(forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w) ->YfF z l d count cap).
{ intros l d count cap(V1 & V2 & V3)Hw;unfold YfF,Yj in *;rewrite !Sz by(apply Hw;cbn;auto);auto. }
pose proof Raw as(_ & _ & VRaw & PosRaw & SizeRaw & HdRaw & WRaw).
pose proof Stb as(_ & _ & VStb & PosStb & SizeStb & HdStb & WStb).
pose proof(YgKV z u1 bo hp raw rd rc P1 Mz Bz Slot40 Slot1 Live1(Start raw rd rn rc 0(Wz _ _ _ _ VRaw WRaw)PosRaw SizeRaw HdRaw Rrd eq_refl)Loop)as MovedRaw1.
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
pose proof(YbxV YtP z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
destruct Top1 as(hp1 & H1 & (Grow1 & Lim1) & Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct Source as(hs & lp & c0 & Hs & Lp & Nl & Iz & C0 & Src).
pose proof(Yc7 z hp hs H Hs)as Ehs;subst hs.
assert(Capped:w2n hp<=w2n Yy)by exact Lim.
assert(QState:Ycrq Good z raw).
{ exists hp,rd,rn,rc;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact(Wz _ _ _ _ VRaw WRaw)|split;[exact PosRaw|split;[exact SizeRaw|split;[exact HdRaw|split;[exact(Below _ _ Rrd)|split;[exact AlRd|]]]]]]]]].
intros i I;destruct(RowsC i I)as(w & Cw & Gw);exists w;split;[|exact Gw].
unfold Yj in *;rewrite(Sz _(RdIn i ltac:(lia)));exact Cw. }
assert(QInv:loop_inv Good P1 z bo raw lp c0 z).
{ split;[exact Mz|split;[exact Bz|split;[exact Slot1|split;[exact Live1|split;[reflexivity|split;[exact QState|split;[exact Lp|split;[exact Nl|exists 0;split;[lia|exact Iz]]]]]]]]]. }
assert(QSrc:forall i,i<c0 ->(P1(lp+n2w(i*8))%w \/Yql(lp+n2w(i*8))%w) /\exists w,Yj z lp(i*8)=Word w /\Good w).
{ intros i I;destruct(Src i I)as([(A & B)|A] & R);(split;[|exact R]);[left;split;[exact A|left;exact B]|right;exact A]. }
destruct(YkqC Good P1 z bo raw lp c0 QSrc ltac:(lia)Slot40 z u1 QInv Loop)as(_ & _ & _ & _ & _ & (qh & qd & qn & qc & Qh & _ & _ & Qw & Qpos & Qsize & Qhd & Qend & Qal & Qrows) & _).
pose proof(Yc7 u1 hp1 qh H1 Qh)as Eqh;subst qh.
assert(QPlace:(qd=rd /\qc=rc) \/w2n hp<=w2n qd).
{ destruct MovedRaw1 as(h2 & d2 & n2 & c2 & Hh2 & (_ & Lh2) & Vq & _ & _ & _ & _ & Eq2 & Pl).
destruct(YbmO u1 raw qd qn qc d2 n2 c2 Qw Vq ltac:(lia)ltac:(lia))as(-> & ->);exact Pl. }
clear Src QSrc QInv QState.
destruct(Yblh u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(Yatd YsL stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_ & Keep2).
assert(NoInit:forall p s args,reached YEr u1 p s ->YJ p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
pose proof(YaZE YEr u1(w2n hp)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi & _);lia);exact(Keep1 a I). }
pose proof Top2 as(hx & Hx & (Growx & Limx) & _).
destruct(QaaG.Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72 & Slot72) & (hz & dz & nz & cz & Hz & Vz & Pos & Size & Hd & (End & _) & Sep)).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia.
- pose proof(HeadRaw o Io)as E;unfold YS in Hdr,Headers;pose proof(Oct o Io);lia. }
pose proof(Yc7 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yaj x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite <-(proj2 Mz);exact Dom72|unfold Yj in *;rewrite Kept;[exact Slot72|]].
destruct Stb as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
set(P3:=fun a=>P2 a \/(w2n qd<=w2n a /\w2n a+8<=w2n qd+8*qc)).
assert(Growx1:w2n hp1<=w2n hx).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as(h3 & Hh3 & (G3 & _) & _).
pose proof(Yc7 x hx h3 Hx Hh3)as Eh3;(rewrite Eh3 in G3||rewrite<-Eh3 in G3);exact G3. }
assert(Edz:dz=sd /\cz=sc).
{ pose proof(Below _ _ Rsd);exact(YbmO z stb dz nz cz sd sn sc Vz(Wz _ _ _ _ VStb WStb)ltac:(lia)ltac:(lia)). }
destruct Edz as(-> & ->).
assert(Live2:YC1 x stb P3).
{ exists hx,sd,nz,sc;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vz.
- intros a[I|(I1 & I2)];[destruct(Sep a I);split;[lia|assumption]|].
pose proof(Below _ _ Rstb);pose proof(Below _ _ Rsd);split;[lia|].
destruct QPlace as[(-> & ->)|Far];[|lia].
unfold YS in Hdr,Data,Apart;lia. }
assert(StbX:Y4J hx stb sd sc x).
{ exists hx,sd,sn,sc;split;[exact Hx|split;[lia|split;[|split;[exact PosStb|split;[exact SizeStb|split;[lia|split;[exact HdStb|split;[pose proof(Below _ _ Rsd);lia|left;auto]]]]]]]].
assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
pose proof(Wz _ _ _ _ VStb WStb)as Vq;unfold YfF,Yj in *;rewrite !Hw by(cbn;auto);exact Vq. }
assert(MovedStb:Y4J hp stb sd sc x).
{ refine(Yd38 hp stb sd sc z x hx(Start stb sd sn sc 0(Wz _ _ _ _ VStb WStb)PosStb SizeStb HdStb Rsd eq_refl)Hx ltac:(lia)_ _).
- intros h Hh;rewrite <-(Yc7 z h hp Hh H);lia.
- intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);pose proof(Oct o Io);lia|right;exists o;auto]. }
destruct(YgIT caller x t1 bo stb P3 hx sd sc Mc Atx Mx Bx Slot72x Live2 StbX Push)as(w & u & MovedWX & Rest & Lw & Kw & Mw & Dw & Bw & Topw & E1 & E2 & E3 & (Pw & Sw) & Edge & Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
pose proof(YjJX hx hp stb sd sc w Growx MovedWX)as MovedW.
assert(MovedRaw:Y4J hp raw rd rc w).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw & Hw & (Groww & Limw) & _).
refine(Yd38 hp raw rd rc u1 w hw MovedRaw1 Hw Limw _ _).
- intros h Hh;rewrite <-(Yc7 u1 h hp1 Hh H1);exact Groww.
- intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Step:(forall k,List.In k(strlit "bs"::strlit "ts"::YZR) ->FLOOKUP(globals w)k=FLOOKUP(globals z)k) /\memaddrs w=memaddrs z /\be w=be z /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->outside YiZ a ->memory w a=memory z a).
{ split;[|split;[|split]].
+ intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+ rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+ rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+ intros a _ Hi Free1;rewrite Kw by(left;exact(conj Hi(or_introl Free1)));apply Kept;exact(conj Hi(or_introl Free1)). }
assert(Extra:rows_state Good w raw stb).
{ pose proof(YaZE YEr u1(w2n hp1)(proj1 M1)NoInit YsL rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj(N.le_refl _)Lim1)Al1)))stable_push x At1 rows_mark)as Top3.
destruct(Topw _ Top3)as(hw & Hw & (Groww & Limw) & Alw).
assert(Same:forall o,List.In o[0;8;16] ->memory w(raw+n2w o)%w=memory u1(raw+n2w o)%w).
{ intros o Io;assert(Hi:w2n(raw+n2w o)%w+8<=w2n hp)by(rewrite(HeadRaw o Io);pose proof(Below _ _ Rraw);pose proof(Oct o Io);lia).
rewrite Kw by(left;split;[exact Hi|right;exists o;auto]);apply Keep2;lia. }
assert(Vw:YfF w raw qd qn qc)by(unfold YfF,Yj in *;rewrite !Same by(cbn;auto);exact Qw).
split.
- exists hw,qd,qn,qc;split;[exact Hw|split;[exact Alw|split;[exact Limw|split;[exact Vw|split;[exact Qpos|split;[exact Qsize|split;[exact Qhd|split;[lia|split;[exact Qal|]]]]]]]]].
intros i I;destruct(Qrows i I)as(v & Cv & Gv);exists v;split;[|exact Gv].
assert(Ei:w2n(qd+n2w(8*i))%w=w2n qd+8*i)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hp1);lia]).
unfold Yj in *;rewrite Kw by(right;rewrite Ei;lia);rewrite Keep2 by(rewrite Ei;lia);exact Cv.
- intros dA nA cA dB nB cB V V2 Lc Lc2.
destruct(YbmO w raw dA nA cA qd qn qc V Vw Lc ltac:(lia))as(-> & ->).
destruct MovedWX as(h3 & d3 & n3 & c3 & Hh3 & (_ & Lh3) & V3 & _ & _ & _ & _ & Eq3 & Pl).
destruct(YbmO w stb dB nB cB d3 n3 c3 V2 V3 Lc2 ltac:(lia))as(-> & ->).
pose proof(Below _ _ Rsd).
destruct Pl as[(-> & ->)|Far];[|left;lia].
destruct QPlace as[(-> & ->)|Far];[exact Apart|right;lia]. }
exists w,u;split;[exact Extra|];split;[exists hp;exact(conj H(conj(conj MovedRaw MovedW)(conj(Topw _ Top2)Step)))|];split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(QaaG.YSH O bs bo log rcs j raw rd stb sd rc sc a A))]]. }
destruct Step as(St1 & St2 & St3 & St4).
exact(YbDI O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early YiZ Free caller z w hp Cz H(Topw _ Top2)St1 St2 St3 St4).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y5q YsL YVp late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v & Pv & Inside).
destruct(Yb52 _ _ _ _ _ _ _ Path Pv)as(_ & <-).
exact(Sites q y Inside Mark).
-  
intros c Nl0 Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi & _)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(Qcw.YeV(strlit "nl")(YtP,z)YbOX _ _ Loop(or_introl eq_refl));exact Nl0).
rewrite(Sw a Hi).
rewrite(YcCd u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit
(cut_path_reaches _ _ _ _ _(Yatd YsL stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Ycxh z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End BloomLoop.

Module BloomPrefix.
Import Qauw Qar Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah QU.
Import Qan Qaj QQ Qab Qai Qaf QJ Qcn Qnu Qaa QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qnt Qaz QaD Qar Qae Qnu Q9H Qag Qig Qac Qax Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY Qapw QaM Qkg Q6S Qai5 QavD Qqa QfB Qac QaOi QaOR QaPA BloomPush BloomLoop.
Local Opaque evaluate guestAst Yi.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk0:=(fun O=>Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YiZ bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yex caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Storage:YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(YbZ,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Hypothesis Headers:YS raw 24 sd(8*sc).
Hypothesis Caps:3<=rc /\3<=sc.
Hypothesis Apart:YS rd(8*rc)sd(8*sc).
Variable Good:word 64->Prop.
Hypothesis RowsC:YbZX Good caller rd rn.
Hypothesis RdIn:forall i,i<rc ->steady O bs log(YAD bo rcs j)(rd+n2w(8*i))%w.
Hypothesis AlRd:(rn=0 \/aligned 3 rd) /\funded_array raw rd rc.
Hypothesis Source:forall z,YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->
reached YbZ caller Yti z ->Yg8X bo rcs j raw rd stb sd rc sc Good z.
Theorem prefix_rows:rows_state Good u raw stb.
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
destruct(early_exit O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as(z & t & Path & Inv & Hz & Tail & D1 & D2 & D3).
pose proof(proj2(YcwI O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run))as Small.
pose proof(YeSr O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout Early start caller cut M0 Base Root Query Held Storage P Run)as Whole.
pose proof Storage as(_ & Free & Before & Rows & Scan & _).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YkWB O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Before)rcs j raw rd stb sd rn rc sn sc Free Rows Headers Apart Good RowsC RdIn AlRd z t(Source z Inv Hz At)Inv At Tail)
as(w & v & RowsW & (hz & H & (Mraw & Mstb) & Ptr & Nm & Dm & Bt & Wr) & Atw & C & Out & Last & E1 & E2 & E3 & _ & Keep).
assert(Cw:YaZP O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(YaHH caller z w(Hz Nz)_)].
destruct(Yc7q z t Tail)as(cnt & Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
pose proof(proj1(proj1 Inv):Pk z)as Pz.
destruct(Yf1I O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early W Free z w hz Pz H Ptr Nm Dm Bt Wr)as(stop & Stop & Grow & Pw).
set(Y:=Yd5m O hz stop)in *.
assert(Inc:forall b len,O b len ->Y b len)by(intros;left;assumption).
pose proof(YcVU O ws item bs pl rows n bo arr tx log buf fence first Layout Y Inc)as LayY.
pose proof(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World LayY Run Time)as QueryY.
set(J:=carry Y ws item bs pl rows n bo arr tx log buf msg fence first(fun _ _=>False)w).
assert(JData:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->J s ->J t)
by(intros s q A1 A2 A3 A4;exact(Yaz9 Y ws item bs pl rows n bo arr tx log buf msg fence first _ w s q A1 A2 A3 A4)).
assert(Jv:J v).
{ refine(Yg1E O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Held Scan J JData _ w v Atw Cw(Yego Y ws item bs pl rows n bo arr tx log buf msg fence first _ w Pw)Out Last).
intros p x f args b ls rt key r y Writer Here Ax Enter _ Kx Addr Jx Ex.
destruct(YcF5 Y ws item bs pl rows n bo arr tx log buf msg fence first LayY start caller M0 Base Root QueryY p x f args b ls rt Writer Here Ax Enter(proj1 Jx)key Kx Addr r y Ex)as(_ & Pt & Kt).
exact(Ydl2 Y ws item bs pl rows n bo arr tx log buf msg fence first _ w x y Jx Pt(YaAZ bs tx log msg fence first x y ls Kt)). }
assert(F1:Yx u=Yx cut)by exact(f_equal(@Yx HostMemory.HostMemory) (eq_sym Frame)).
assert(F2:memaddrs u=memaddrs cut)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(F3:be u=be cut)by exact(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame)).
assert(Ju:J u)by exact(JData v u(eq_trans F1(eq_trans D1 E1))(eq_trans F2(eq_trans D2 E2))(eq_trans F3(eq_trans D3 E3))Jv).
destruct Rows as(Raw & Stb & _).
assert(Hw:Yo w stop)by exact Stop.
assert(HSame:forall off l d count cap,YaCe O bs bo log caller rcs j raw rd stb sd rc sc off l d count cap ->
forall o,List.In o[0;8;16] ->memory u(l+n2w o)%w=memory w(l+n2w o)%w).
{ intros off l d count cap(_ & _ & _ & _ & _ & _ & Head)o Io;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct(proj1(Head o Io))as(b & len & Ob & Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest). }
pose proof(HSame 40 raw rd rn rc Raw)as SameR;pose proof(HSame 72 stb sd sn sc Stb)as SameS.
destruct(proj1(proj2 Pz))as(h & _ & _ & _ & Hh & _ & _ & BsTx & TxF & FM & MF & Fh & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Yc7 z hz h H Hh)as E;subst h.
destruct(proj1(proj2(proj1 Ju)))as(top & _ & _ & _ & Htop & Altop & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BoundY).
destruct RowsW as((hw & d & n1 & c & Hhw & Alw & Lw & Vw & Pos & Size & Hd & End & AlD & RowsD) & ApartW).
pose proof(Yc7 w stop hw Hw Hhw)as E;subst hw.
assert(Place:((d=rd /\c=rc) \/w2n hz<=w2n d) /\rc<=c).
{ destruct Mraw as(h2 & d2 & n2 & c2 & Hh2 & (_ & Lh2) & V2 & _ & _ & C2 & _ & Eq2 & Pl).
destruct(YbmO w raw d n1 c d2 n2 c2 Vw V2 ltac:(lia)ltac:(lia))as(-> & ->);split;[exact Pl|exact C2]. }
destruct Place as(Place & Three).
assert(Low:w2n log+YH<=w2n hz /\w2n(YE bs)+64<=w2n hz).
{ destruct Raw as(_ & _ & _ & _ & _ & _ & Head).
destruct(proj1(Head 0 ltac:(cbn;auto)))as(b & len & Ob & L1 & L2 & _);pose proof(Bounds b len Ob);lia. }
assert(EndU:w2n d+8*c<=w2n top).
{ destruct Place as[(-> & ->)|Far].
- destruct(Free rd(8*rc)(or_intror(or_introl(or_intror(conj eq_refl eq_refl)))))as((B & L & I & Fit) & _);pose proof(BoundY B L(Inc _ _ I));lia.
- assert(I:Y d(8*c))by(right;lia);pose proof(BoundY d(8*c)I);lia. }
assert(DSame:forall i,i<n1 ->memory u(d+n2w(8*i))%w=memory w(d+n2w(8*i))%w).
{ intros i I;apply(proj2(proj2 Ju));split;[|intros b len[]].
destruct Place as[(-> & ->)|Far].
- destruct(proj1(RdIn i ltac:(lia)))as(b & len & Ob & Rest);exists b,len;exact(conj(Inc _ _ Ob)Rest).
- exists d,(8*c);split;[right;lia|split;[lia|split;[lia|]]].
unfold YA;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
split.
- exists top,d,n1,c;split;[exact Htop|split;[exact Altop|split;[exact Max|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[exact EndU|split;[exact AlD|]]]]]]]]].
+ unfold YfF,Yj in *;rewrite !SameR by(cbn;auto);exact Vw.
+ intros i I;destruct(RowsD i I)as(g & Cg & Gg);exists g;split;[|exact Gg];unfold Yj in *;rewrite(DSame i I);exact Cg.
- intros d1 m c1 d2 m2 c2 V1 V2 L1 L2;refine(ApartW d1 m c1 d2 m2 c2 _ _ L1 L2);unfold YfF,Yj in *.
+ rewrite <-!SameR by(cbn;auto);exact V1.
+ rewrite <-!SameS by(cbn;auto);exact V2.
Qed.
End Exit.
End BloomPrefix.

Module BloomTx.
Import Qauw Base Classical words finite_map string mlstring panSem panProps Ast lemmas panLang Parameters alignment SourceSemantics HostMemory asm extra Qig QY QT Qah QU Qan.
Import Qaj QQ Qai Qaf QJ Qcn Qaa QaR QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q0y Qa8 Qbk QaU Qch QjH QaM Qabu Qabl Qaz QaD Qae Qh5 Q9H Qig Qac Qax Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q6y QacR QKN Q64 QKp QZ ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 Qacx QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY Qapw QaM Q6S Qai5 QavD Qqa QaR Qac QaOi QaOR Qau QaPA QgA QfR Qait Qt8 QxB QxS Qtb QSb QKB QLL QlT.
Import QN Qad Qako QCv QbiJ QbsP Qcd9 BloomPush BloomLoop BloomPrefix QdR0 FunctionalExtensionality.
Local Opaque evaluate guestAst Yi.
Definition Ya8V(hc w:word 64):=w2n YF<=w2n w /\w2n w+40<=w2n hc.
Lemma YfuE(bo rcs:word 64)j j1:(n2w j:word 64)=n2w j1 ->YAD bo rcs j=YAD bo rcs j1.
Proof.
intro E.
assert(X:forall h:bool,(rcs+n2w(16*j+(if h then 8 else 0)))%w=(rcs+n2w(16*j1+(if h then 8 else 0)))%w).
{ intro h;rewrite <-!word_add_n2w,<-!word_mul_n2w,E;reflexivity. }
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold YAD.
assert(Y:(fun h:bool=>b=(rcs+n2w(16*j+(if h then 8 else 0)))%w)=(fun h:bool=>b=(rcs+n2w(16*j1+(if h then 8 else 0)))%w))
by(apply functional_extensionality;intro h;rewrite X;reflexivity).
exact(f_equal(fun Q=>len=8 /\((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/ex Q))Y).
Qed.
Lemma YgFr(bo rcs:word 64)j j1 raw rd stb sd rc sc:(n2w j:word 64)=n2w j1 ->
YiZ bo rcs j raw rd stb sd rc sc=YiZ bo rcs j1 raw rd stb sd rc sc.
Proof.
intro E;pose proof(YfuE bo rcs j j1 E)as W.
apply functional_extensionality;intro b;apply functional_extensionality;intro len;unfold YiZ.
exact(f_equal(fun Q=>Q b len \/((b=raw /\len=24) \/(b=rd /\len=8*rc)) \/(b=stb /\len=24) \/(b=sd /\len=8*sc))W).
Qed.
Lemma Yll5 O item bs bo arr tx log msg fence first be0 rcs skey fee j j1 raw rd stb sd rn rc sn sc out del(caller:S):
(n2w j:word 64)=n2w j1 ->w2n rcs+16*j1+24<dimword 64 ->
YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller ->
YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j1 raw rd stb sd rn rc sn sc out del caller.
Proof.
intros E Low(Scr & Free & Early & Rows & Scan & Pub).
pose proof(YfuE bo rcs j j1 E)as W0.
pose proof(YgFr bo rcs j j1 raw rd stb sd rc sc E)as W1.
split;[exact Scr|split;[rewrite<-W1;exact Free|split;[|split;[|split;[rewrite<-W1;exact Scan|]]]]].
- unfold YazQ in *;rewrite<-E,<-W0;exact Early.
- unfold Yayd,YaCe in *;rewrite<-W1,<-W0;exact Rows.
- intro Nz;destruct(Pub Nz)as(logs & hp & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _).
assert(Same:j=j1).
{ pose proof(w2n_lt out);apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. }
subst j1;exact(Pub Nz).
Qed.
Lemma YkWG O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)
input ctxt s0 k lower(caller cut u:S)(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yex caller ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YbZ,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yo caller hc ->
Yba start ws ->YrO O ws item bs pl rows n bo arr tx log buf fence first ->
YWm O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->
Ype O ws item bs pl rows n bo arr tx log buf msg fence first caller ->
(forall b len,YiZ bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->
YZ caller bs tx msg fence first(fun p l=>p=packet /\l=96) ->YaxP caller packet ->
w2n YF<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->
w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->
YS rdata(8*rcap)sdata(8*scap) ->((rn=0 \/aligned 3 rdata) /\funded_array raw rdata rcap) ->YbZX(Ya8V hc)caller rdata rn ->
O rdata(8*rcap) ->w2n log+YH<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
(forall en,reached YbZ caller(Yh guestFn_encode_receipt)en ->Ybjp en) ->
(del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yb9k caller packet) ->
rows_state(Ya8V hc)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC RdO LogRd KeyRd Logs NoTable Table.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart
(Ya8V hc)RowsC _ AlRd _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yq;lia).
split.
+ exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YA;lia]]].
+ intros b len(-> & [(c1 & C1 & ->)|(h1 & ->)]);right.
* assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
* assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yq by lia;lia.
- intros z Inv Hz Az.
destruct(Ylf2 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table hc z Hc0 Inv Hz Az)
as(lp & c0 & Lp & Nl & Iz & Small0 & Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz & _ & _ & _ & Hhz & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|]]]]].
intros i I a;destruct(Cells i I)as(Place & w & Hw & Good);split;[|exists w;exact(conj Hw Good)].
destruct Place as[(((b & len & Ob & _ & _ & Fit) & _) & Up)|Sc];[left|right;exact Sc].
split.
+ pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+ intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem YkWs input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner
c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yex caller ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YbZ,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->
Yo caller hc ->Ya caller(strlit "out")packet ->
Yae5 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->Ybx caller msg ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->
3<=rcap ->3<=scap ->w2n raw+24<=w2n stable ->
(forall b len,Yi3 raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->
YZ caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->
Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->
w2n YF<=w2n bo ->w2n log+YH<=w2n rdata ->w2n(YE bs)+64<=w2n rdata ->
YS rdata(8*rcap)sdata(8*scap) ->((rn=0 \/aligned 3 rdata) /\funded_array raw rdata rcap) ->YbZX(Ya8V hc)caller rdata rn ->
Ycx4 caller(fun _=>True) ->
(Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) ->
(Yj caller packet 24<>Word(n2w 0) ->Yb9k caller packet) ->
rows_state(Ya8V hc)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O & ws & item & be0 & rcs0 & skey & fee & j & raw1 & rd & stb & sd & rn0 & rc & sn0 & sc & out & del & World & Lay & Stor & Pk & Gaps & Older & _)
WarmC((_ & hp & _ & VA & _) & (Rt1 & _) & _ & (hp2 & H2 & OwnL) & _)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd RowsC Inputs NoTable Table.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
set(V:=Yi3 raw rdata rcap stable sdata scap)in *.
pose proof VA as(Hh & _ & (_ & Sraw) & (_ & Sstb) & ((Vr1 & Vr2 & Vr3) & PosR & SzR & HdR & EdR) & ((Vs1 & Vs2 & Vs3) & PosS & SzS & HdS & EdS) & _ & _ & (Low88 & _) & _).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h & _ & _ & _ & Hc & _ & _ & BsTx & TxF & FM & MF & Fh & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Yc7 caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_ & Free & _ & (((_ & Tr) & _ & (Wr1 & Wr2 & Wr3) & Pr & Zr & Hr & _) & ((_ & Ts) & _ & (Ws1 & Ws2 & Ws3) & Ps & Zs & Hs & _) & _) & _).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,YiZ bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B & L & Ob & Fit) & _);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo /\len=Yc5 bo arr)).
assert(OwnV:YZ caller bs tx msg1 fence1 first1 VL).
{ refine(Yd4 caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Yc5;lia]. }
pose proof(YQ4 caller bs tx msg fence first O VL X(Ye3S caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in *.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YcCC O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(YcVU O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):Ype O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
pose proof Stor1 as(_ & _ & (_ & _ & _ & Index0 & (Rcs1 & _) & _) & _ & (Out0 & DelC & _) & _).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(Yll5 O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,YiZ bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)
by(intros b len I;apply Older;rewrite(YgFr bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:YZ caller bs tx msg fence first(fun p l=>p=packet /\l=96)).
{ refine(Yg0b caller bs tx msg fence first X _ RtX _);intros b len(-> & ->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;lia);congruence. }
subst rn0.
destruct Inputs as(o & Oo & _ & Sponge & Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(YkWG O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del
input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC
ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re)
(fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End BloomTx.

Module BloomRows.
Import Q3d Q2c QYS QYJ QUD Qaf7 QLg Q7e QaqZ Qasn QZu Qar9 QZl Q0S Qei QKU Qcq Qd8 Qct QeZ ProtectedGlobal Qfa QbO QcS.
Import Qef QdR Qat QcN Qgy Qaw Qd5 QLR QaC QaP Qh3 Qi5 QiE Qls Qd0 Qjd Qa0 QKt QeH Qdf Q0e Qb0 Qcw Qdc.
Import QX3 QazP Qaxd QazO QaAW QaQa QaBc QaoG QaB6 QasE QaqD QaCT QawV Qaso QpX QbUC Qauw Q0y Qch Qiw Qabu Qabl Q9H Qbz.
Import Q6y ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qacx Qadq Qabm QafH QadY QafU QafI Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ.
Import QaaG Qatg QavY QaY Qapw Q6S Qai5 QavD QfB QaOi QaOR QaPA QSb Qauc QaDD QasD Qaid QarZ QRj Qaaa Qag2 Qar0 QWs QKM.
Import QhO QNu Qye QOs Qyo QOd QJp Qax QaZ Qahh QWD QU8 QT5 QWq QKL QUF QSF QW5 Qbb QXs QPO Q3V QqJ Q0u.
Import QajM Qait QaGJ Q7y Qaj5 Qant alist QT QU Qan Qad Qaq Qbu Qae Qaf alignment Ql7 Qtr Q92 Q6j QUG Qn2 QqZ Qr6.
Import QsT QuY Qnw Qde QQa Q9u QT6 QSx Qxb Qbk QaU Qba Qah Qig Qaq0 QapP QgF Qdv QZ QTP Qaq1 QarA Qaqb QVe.
Import QamB QalA QMR Qaa Base Classical words lemmas finite_map extra string mlstring asm Lia Ast HostMemory SourceSemantics Parameters panLang panSem panProps QG QN Qai.
Import QQ QY QaM Qb2 Qb7 Qam Qa8 Qbt QJ Qac QCA QagS QG8 Q1A Qafb QtG Qaj Qab Qaiu QaoH QNC QRA QXx Qk1.
Import Qvq QfG Q1y Qzn QDN Qat2 QSa Qafo Qago Qaiv QabD Q6J QabR Qab9 Qahy QKB QCn Qtb Qt8 QxB QxS QLL Qly QKP.
Import Qn7 Qahz Qaig QaFb QaHL QavF QaNH QbEH QcdM Qbkw Qari QbLA Qako Qasp Qans QcG QI5 QaOk QaUS Qcd9 Qddm QcPL QbsP BloomPush.
Import BloomLoop Qddn Qddo BloomTx Qbvk Qddl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition block_rows(raw stable:word 64)(s:S):=exists hp d n c d2 n2 c2,
Yo s hp /\w2n hp<=w2n Yy /\
YfF s raw d n c /\0<c /\n<=c /\w2n raw+24<=w2n d /\w2n d+8*c<=w2n hp /\((n=0 \/aligned 3 d) /\funded_array raw d c) /\YbZX(Ya8V hp)s d n /\
YfF s stable d2 n2 c2 /\w2n stable+24<=w2n d2 /\w2n d2+8*c2<=w2n hp /\YS d(8*c)d2(8*c2).
Lemma YibG(a b0:N):(n2w a:word 64)=n2w b0 ->8*a<=w2n Yy ->8*b0<=w2n Yy ->a=b0.
Proof. exact(YfzS a b0). Qed.
Lemma Ye3l(hp top w:word 64):w2n hp<=w2n top ->Ya8V hp w ->Ya8V top w.
Proof. unfold Ya8V;lia. Qed.
Lemma YhLV raw stable(s t:S)hp top:Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
(forall a,w2n raw<=w2n a \/w2n stable<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->block_rows raw stable s ->block_rows raw stable t.
Proof.
intros H T Span Keep(h0 & d & n & c & d2 & n2 & c2 & H0 & _ & (A1 & A2 & A3) & Pos & Fit & Hd & Ed & Al & Good & (B1 & B2 & B3) & Hd2 & Ed2 & Apart).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h0.
pose proof(w2n_lt hp)as Small.
exists top,d,n,c,d2,n2,c2.
assert(K:forall(l:word 64)o,w2n raw<=w2n l \/w2n stable<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yq;lia).
apply Keep;rewrite Eo;[destruct L;[left|right];lia|lia]. }
split;[exact T|split;[exact(proj2 Span)|split;[|split;[exact Pos|split;[exact Fit|split;[exact Hd|split;[lia|split;[exact Al|split;[|split;[|split;[exact Hd2|split;[lia|exact Apart]]]]]]]]]]]].
- unfold YfF,Yj in *;rewrite !K by(first[left;exact(N.le_refl _)|lia]);auto.
- intros i I;destruct(Good i I)as(w & Hw & Bw);exists w;split;[|exact(Ye3l hp top w(proj1 Span)Bw)].
unfold Yj in *;rewrite K by(first[left;lia|lia]);exact Hw.
- unfold YfF,Yj in *;rewrite !K by(first[right;exact(N.le_refl _)|lia]);auto.
Qed.
Lemma YhLW(s:S)bo raw stable:Yj s bo 40=Word raw ->w2n YF<=w2n raw ->block_rows raw stable s ->
exists data m cap,m<=8388608 /\YbbN s bo raw data m cap.
Proof.
intros Slot Low(hp & d & n & c & d2 & n2 & c2 & H & Lim & Words & Pos & Fit & Hd & Ed & (_ & bytes & Built & Space) & Good & _).
exists d,n,c;split.
{ apply(HeapBloom.vector_limit n c bytes Built);[|exact Fit].
  change(w2n Yy)with 2952790016 in Lim.
  change(w2n YF)with 2701132496 in Low;lia. }
exists hp;split;[exact H|split;[exact Slot|split;[exact Low|split]]].
- exact(conj Words(conj Pos(conj Fit(conj Hd(conj Ed Lim))))).
- exact Good.
Qed.
Theorem YkWR input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymr start bo pl bs cell ->reached QG.entry_call start YaW first ->
YbO first bo arr pl rows n bs cell ->
Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->
reached QG.entry_call start Yar en ->
evaluate(Yar,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
YCR start bo arr pl rows n bs cell raw stable rcs en ->
YaSk en fin rv lower site ls mid val caller z u mark ->
Yha0 start lower en caller u fin bo arr pl rows n bs cell raw stable rcs ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->
Yemt start low ->message_rows start low ->YcY6 start low ->YeBb start(low+13) ->
(forall caller,reached QG.entry_call start Yex caller ->Ycx4 caller(fun _=>True)) ->
block_rows raw stable en ->block_rows raw stable fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Lists Ends Kept Rows0 None0 Returned Callers RowsE.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_ & Seen & Enter & Body & _ & Name & Visit & _).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx & rdata & rn & rcap & sdata & sn & scap & log1 & buf & dir1 & floor1 & msg1 & fence1 & first1 & packet1 & stop1 & owns1 & held & rdata1 & rn1 & rcap1 & sdata1 & sn1 & scap1 & cut & top &
Pt & (RCap & SCap) & VecE & World & (LogBo & Heads0 & BoArr & ArrTx & KeyBo & HRaw & Front) & Vtx & Run & Frame & Tc & New & PtF & Lim & Rise & DataF).
destruct New as(topU & PU & _ & _ & ((R1 & R2 & R3) & RPos & RSz & RHd & REd & RCapU) & ((S1 & S2 & S3) & SPos & SSz & SHd & SEd & _)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=Yi3 raw rdata1 rcap1 stable sdata1 scap1)in *.
assert(HdRS:w2n raw+24<=w2n rdata /\w2n rdata+8*rcap<=w2n tx /\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? & _ & _ & _ & (_ & _ & _ & ? & _) & _);auto. }
destruct HdRS as(HdR & EdR & EdS).
pose proof(Yn _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YCf _ _ _(YN _ _(proj1 M)_ _ Msg)Body)as(packet & Ev & _);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)
by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State
(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))
as(tx3 & log3 & buf3 & dir3 & floor3 & msg3 & fence3 & first3 & stop3 & j3 & rd3 & sd3 & rc3 & sc3 & Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_ & _ & Own3 & _ & _ & Warm3) & _ & _ & _ & _ & _ & Arch3 & _ & _ & Pt3 & _ & _ & _ & Lg3 & _ &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Room3 & Size3).
assert(tx3=tx)by(unfold Yo in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_ & _ & _ & _ & (Jc & _) & _).
assert(log3=log1).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YN _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
destruct RowsE as(he & d & nn & cc & d2 & n2 & c2 & He & LimE & WR & PosR & FitR & HdR0 & EdR0 & AlR & GoodE & WS & HdS0 & EdS0 & ApartE).
assert(he=tx)by(unfold Yo in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE & _ & (_ & SlE40) & (_ & SlE72) & (VWr & _ & FRn & _ & (EdR1 & _)) & (VWs & _ & _ & _ & (EdS1 & _))).
destruct(YbmO en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(YbmO en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_ & Q1 & _);destruct VWr as(_ & Q2 & _);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(YibG nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn & _) & _) & _).
pose proof CatEn as(_ & (idx9 & h9 & key9 & log9 & bs9 & tab9 & _ & _ & _ & _ & _ & _ & _ & _ & Fields9 & _) & _).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(YN _ _(proj1 M)_ _ Root)
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))
as(SameM & jn & Ix & RowRaw & BoRcs).
pose proof ReadyC as(_ & hC & LimC & (HcC & _) & _ & RcsC).
pose proof Own3 as(ho & _ & _ & _ & Ho & _ & _ & _ & TxF3 & FM3 & MF3 & FH3 & _).
assert(ho=hC)by(unfold Yo in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(GoodC:YbZX(Ya8V hC)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w & Hw & Bw);exists w;split;[|refine(Ye3l tx hC w _ Bw);lia].
unfold Yj in *;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YA;rewrite Yq by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yb9k caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:Ybbo(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q & [] & _)]. }
assert(RowsU:rows_state(Ya8V hC)u raw stable).
{ refine(YkWs input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs
log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC
D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3
(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab). }
destruct RowsU as((hU & dU & nU & cU & HU & _ & LU & WU & PU0 & FU & HdU & EdU & AlU & GoodU) & ApartU).
assert(hU=topU)by(unfold Yo in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(YbmO u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(YdoP caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YA;rewrite Yq by lia;lia. }
exists top,rdata1,nU,rcap1,sdata1,sn1,scap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact PU0|split;[exact FU|split;[exact HdU|split;[lia|split;[exact AlU|split;[|split;[|split;[exact SHd|split;[lia|]]]]]]]]]]]].
- destruct WU as(Q1 & Q2 & Q3);unfold YfF,Yj in *.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto.
- intros i I;destruct(GoodU i I)as(w & Hw & Bw);exists w;split;[|refine(Ye3l hC top w _ Bw);lia].
unfold Yj in *;rewrite(KF rdata1(8*rcap1)(8*i))by(first[right;left;split;reflexivity|lia]);exact Hw.
- unfold YfF,Yj in *;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto.
- exact(ApartU rdata1 rn1 rcap1 sdata1 sn1 scap1(conj R1(conj R2 R3))(conj S1(conj S2 S3))ltac:(lia)ltac:(lia)).
Qed.
End BloomRows.

Module BloomExit.
Import QaH Qay Qaw Qct Qa5 QaZ Qcw Qb0 Q49 Qc2 QYs QfT Qi5 QA5 Qt2 QcQ Qap Qft QaDF Qa8d QaZT Qa8c QaC Qat.
Import QcG QeZ Qana QaP QlA Qbe Qyb Qd1 Qbw QaS2 Qaq7 Qei Qs1 QbK ProtectedGlobal Qa9r QDI Qarn QaYd Qdj Qcs Q0y Qch Qabu.
Import Qabl Q9H Qax Qbz Q6y ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qacx Qadq Qabm QafH QadY QafU QafI Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC.
Import Q73 QafV QajN QadJ QaaG Q6S Qapw Qai5 QavD Q7y QPG QRG QawW QbBc QaUS QbcB Qa1t Qb6i Qddj Qcd9 Qb0c alist QT QU.
Import Qbu Qae Qaf alignment Ql7 Qtr Q92 Q6j QI5 QUG Qn2 QqZ Qr6 QsT QuY Qnw Qde QQa Q9u QT6 QSx Qxb Qbk QaU.
Import Qah Qig Qaq0 QapP QgF QTP Qaq1 QarA Qaqb QVe QamB QalA QMR Qcx Qaa Base Classical words lemmas finite_map extra string mlstring asm.
Import Lia Ast HostMemory SourceSemantics panLang panSem panProps QG QN Qai QQ QaM Qb2 Qec Qam Qa8 QJ Qac QCA QagS QG8 Q1A Qafb QtG.
Import Qau Qaj Qaiu QaoH QNC QRA QXx Qk1 QfG Q1y Qzn QDN Qat2 QSa Qago Qaiv QabD Qari Q6J QabR Qahy QKB QCn Qtb.
Import Qt8 QxB QxS Qako QLL Qly QKP Qn7 Qms QRw QaKV QaIx QaKW Qafo Qab9 QaMv QayF QmW Qdv QaL8 QaOl QX6 Qad9 Qajl.
Import Qawf QaL7 QaOm QaL9 QaOo QavF QaM9 Qaz9 Qwr Qazw QaBs QbEz QCB QjQ QaBL QaNH QaLA Qasp Qahz QcyU QdC QcB Qgi QC8.
Import Qbvk BloomTx Qddl BloomRows Qddn Qddo Qddm QcPL QbsP QcnG QbiU Qddq Qddr QdR4 QaUe Qa84 Qczo QJV Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YcrX(start:S)(lower:N):=
forall b last,reached QG.entry_call start YaW b ->reached YaW b Ygg last ->lower<=clock last ->
exists bo arr pl rows n bs c raw stable rcs nib data m cap,
YaFR start bo arr pl rows n bs c raw stable rcs /\
Ya last(strlit "pl")pl /\
FLOOKUP(globals last)YaD=Some(ValWord nib) /\FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) /\
w2n nib+64<=w2n c /\w2n nib+64<=w2n pl /\
QaMx.Yai8 start last bo arr pl rows n bs c /\
YCR start bo arr pl rows n bs c raw stable rcs last /\
Qbhh.Yacd last bo arr /\m<=8388608 /\YbbN last bo raw data m cap.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YlS d s0 k ->YcrX(set_clock k s0)(1+1)).
Lemma YfL0(start:S)lo hi:lo<=hi ->YC QG.entry_call start lo ->YB QG.entry_call start lo ->
YC QG.entry_call start hi /\YB QG.entry_call start hi.
Proof.
intros Le U P;replace hi with(lo+(hi-lo))by lia;generalize(hi-lo)as d;clear Le.
induction d as[|d IH]using N.peano_ind;[rewrite N.add_0_r;exact(conj U P)|].
destruct IH as(U1 & P1);replace(lo+N.succ d)with(lo+d+1)by lia;exact(YcH _ _ _ U1 P1).
Qed.
Lemma fresh_rows bo arr raw stable(t:S):YbrS bo arr raw stable t ->block_rows raw stable t.
Proof.
intros(rdata & sdata & (hp & H & _ & _ & (WR & _ & _ & HdR & (EdR & Lim)) & (WS & _ & _ & HdS & (EdS & _))) & Ra & As).
exists hp,rdata,0,16,sdata,0,16.
split;[exact H|split;[exact Lim|split;[exact WR|split;[lia|split;[lia|split;[exact HdR|split;[exact EdR|split;[split;[left;reflexivity|exact(BloomPush.fresh_array _ _ HdR)]|split;[|split;[exact WS|split;[exact HdS|split;[exact EdS|]]]]]]]]]]]].
- intros i I;exfalso;lia.
- left;lia.
Qed.
Definition rows_ready(start:S)(low:N):=
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) /\
Yemt start low /\message_rows start low /\YcY6 start low /\YeBb start(low+13) /\
(forall caller,reached QG.entry_call start Yex caller ->Ycx4 caller(fun _=>True)).
Theorem YkWw input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YhD start(high+1) ->Ygd start(high+1) ->
Y7q start(high+1) ->YanX start(high+1) ->rows_ready start high ->
YaFR start bo arr pl rows n bs c raw stable rcs ->
YbJI start(high+1)bo arr pl rows n bs c raw stable rcs(block_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends & Kept & Rows0 & None0 & Returned & Callers) (Places & first & Rb & Cat & Praw & Pstable & Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & _ & KeyLo & BoLo).
assert(Tplaces:YNB start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs Rs.
destruct(Yb7Z start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_ & _ & _ & _ & BsLow & _).
destruct Vs as(_ & ((rdata & rn & rcap & sdata & sn & scap & _ & _ & (_ & h9 & _ & (_ & _ & _ & _ & _ & _ & _ & _ & (Hi & _) & _) & _)) & _)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
refine(YhLV raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
exact(fresh_rows bo arr raw stable t(YhkJ input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)).
- intros u v rv Ru Run Tv(Cu & Lu)Ys(Cv & _).
destruct(Yczz start u v(high+1)rv M Ru Run Tv)as(site & ls & mid & val & caller & z & w & mark & la & Path & ToAfter & After & Same).
refine(YkWR input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark
D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers Ys).
refine(YlA2 input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la
D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+ intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+ exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+ exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(Ya55 _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
Theorem YkWN input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ypg start ->YOA start ->low+16<=clock start ->
YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->rows_ready start low.
Proof.
set(lower:=low)in *;intros D start Meter Runs High U P Ends.
assert(Bound:lower<=clock start)by lia.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter lower U P)as(((_ & _ & Work) & Facts) & _).
destruct(Facts Bound)as((Seeds & (_ & _ & Rest & _) & _) & Setters & Auth & _).
destruct(Runs lower Bound U P)as(Txs & Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1 & Debits1).
assert(Seeds1:Yb3 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YAv input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Ya2F input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest
(Yagl start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiU _ _ Setters)
(Yn2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YaLG input ctxt s0 k(lower+1)D U P Seeds
(Ya6m start _(YaNX input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YaPh input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave
(Ya9c input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)
Places Rb Cat Raw Stb Rcs At Time))). }
split;[exact Ends|split;[|split;[|split;[|split]]]].
- exact(Yilv input ctxt s0 k lower D Meter U P Vectors Clears).
- exact(YjG8 input ctxt s0 k D Meter Runs lower Bound U P).
- exact(YeLJ input ctxt s0 k D Meter Runs lower Bound U P).
- replace(lower+13)with(lower+7+6)by lia.
destruct(YfL0 start(lower+1)(lower+7+1)ltac:(lia)U P)as(U8 & P8).
destruct(YfL0 start(lower+1)(lower+7+1+1)ltac:(lia)U P)as(U9 & P9).
destruct(proj2 Meter(lower+7)U8 P8)as((_ & Facts7) & _);destruct(Facts7 ltac:(lia))as((Seeds7 & (_ & _ & Rest7 & _) & _) & Setters7 & Auth7 & _).
destruct(Runs(lower+7+1)ltac:(lia)U9 P9)as(Txs7 & _).
exact(YjfH input ctxt s0 k(lower+7)D U8 P8(YiU _ _ Setters7)Seeds7 Rest7(Yagk start(lower+7+1)Meter)
(proj1 Meter _ U9 P9) (Yn2 start(lower+7)(lower+7+1)ltac:(lia)Auth7)Txs7).
- refine(YgOp input ctxt s0 k lower D _ U P(YcX5 input ctxt s0 k D Meter Runs lower Bound U P)(YeLJ input ctxt s0 k D Meter Runs lower Bound U P)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Theorem YiF2 input ctxt s0 k low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ypg start ->YOA start ->low+17<=clock start ->
YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) ->
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->YcrX start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter low U P)as((_ & Facts) & _);destruct(Facts ltac:(lia))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs low ltac:(lia)U P)as(Txs & Count).
pose proof(Ya9c input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(YkWN input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(YiF1 input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>block_rows raw stable)D U P Seeds Rest Txs Scans Writes
(fun bo arr pl rows n bs c raw stable rcs At=>YkWw input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)
b last Rb Rl Tl)
as(bo & arr & pl & rows & n & bs & c & raw & stable & rcs & nib & At & Pl & N1 & N2 & N3 & N4 & Reads & Loop & Apart & Rows).
assert(Log:exists data m cap,m<=8388608 /\YbbN last bo raw data m cap).
{ pose proof(proj1 At)as Places;destruct Places as(b0 & _ & _ & _ & _ & Sp & Cb & _ & _ & BoLo).
pose proof Loop as((rdata & rn & rcap & sdata & sn & scap & _ & _ & Rdy) & _).
pose proof(YaoC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rdy)as(_ & _ & (_ & Slot) & _).
destruct Rdy as(_ & h9 & _ & (_ & _ & _ & _ & _ & _ & _ & _ & (Hi & _) & _) & _).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
exact(YhLW last bo raw stable Slot ltac:(lia)Rows). }
destruct Log as(data & m & cap & Log).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Log))))))))).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YcMI:covered_exit_facts_late 17.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Yf7))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)Late.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)
by(intros p s r t A Q;exact(Ya5H 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res & t & Run & _ & Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(YiF2 input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End BloomExit.

Module EndLog.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps SourceSemantics Ast Qdx Qa5 QhQ QU QaH QdG Qay Qdt.
Import QT QN QQ Qb3 Qiz Qi2 QtJ QfX Qa0 Qyy Qu1 QNP QNp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4P.
Import Qkr Qavt QbQG QM9 Qbmn Qbal Qczn QdX4 Qaww QaYc Qav QasQ.
Theorem one_block_row {F}(s:state 64 F)hp out st pad front data i:
YP7 s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
YrF front out(Yu2 s data i+n2w 8)%w ->
Qdx.YbV s bloom_log_row 49590002000000.
Proof.
intros Setup P I Safe;pose proof(proj1 Setup)as M;rewrite whole_row.
set(k:=declaration_work YaZB(1+(49590000000000+4))).
assert(B:Qdx.YbV s(Dec(strlit "log")One YczY(Seq YaFe YaZB))
(declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YVM;intros v V.
apply Yze;[intros r t j;apply(YdgX F);exact M|].
intros u Run;pose proof(YP _ _ _ _ Run M)as Mu.
unfold k;apply YVM;intros n N z[= <-].
pose proof(Ycg0 s data i v P I V)as ->.
set(row:=Yu2 s data i)in *;set(b:=set_var(strlit "log")(ValWord row)s)in *.
assert(Sb:YP7 b hp out st pad front).
{ destruct Setup as(Ms & O & Rest);split;[exact Ms|split;[|exact Rest]].
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O. }
pose proof(proj1(YfnG b u hp out st pad front Sb Run))as Su.
assert(L:Ya u(strlit "log")row).
{ destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & t & Args & Look & Exec & _ & ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply Yze.
- apply(block_topic_walk _ hp out st pad front row);[| | |exact Safe].
+ destruct Su as(M1 & O & Rest);split;[exact M1|split;[|exact Rest]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
+ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
End EndLog.

Module EndLogs.
Import alist Base Classical words lemmas string finite_map extra option mlstring panLang panSem panProps Ast Qaa QN QT QU QQ QXD Qat Qmo QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qik Parameters QaY Qex QaC.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP ast QaWE Qae Qa0 QaYE Qah QaZP Qavt QaU9 QaWF Qbn8 QaTp QaEN QazQ QaKp Qaww QaYc QasQ Qbal Qex QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.
Local Abbreviation row:=Qavt.bloom_log_row.
Local Abbreviation rows:=Qavt.bloom_rows.
Import QbEQ EndLog.
Definition block_row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
YP7 s hp out st pad front /\ YaFJ s logs(YrF front out) /\
YmO s logs=n /\ Ya s(strlit "p")(Yn6 s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n /\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma block_rows_work {F}(s:state 64 F)hp out st pad front logs n:
block_row_inv s hp out st pad front logs n n ->
Qdx.YbV s rows(YI rows+(YI rows+49590002000000)*n).
Proof.
intros Init r t k E Good W.
eapply(YnI YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row
(fun s fuel=>block_row_inv s hp out st pad front logs n fuel)49590002000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup & Layout & Len & P & Nn & i & Le & I & ->)G NZ Live B Ok.
pose proof Layout as(D & C & Bounds & Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(YaVf x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite YaEj in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as <-;contradiction].
split.
- intros h Work;exact(one_block_row(dec_clock x)hp out st pad front(Yn6 x logs)i Setup P I(proj2(Cells i L))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YdT0(dec_clock x)u hp out st pad front Setup B)as(Su & Keep).
pose proof(YcI5 x u logs _ Layout Keep)as LayoutU.
assert(Cn:YmO u logs=YmO x logs)by(unfold YmO,QbA.Y8;rewrite Keep by exact C;reflexivity).
assert(Cp:Yn6 u logs=Yn6 x logs)by(unfold Yn6,QbA.Y8;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold block_row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybl(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybl(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhS(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite <-word_add_n2w;exact Next.
Qed.
End EndLogs.

Module EndIndexed.
Import Base Classical words alignment lemmas finite_map alist extra list string mlstring asm panLang panSem panProps Ast SourceSemantics QT QU QQ QN Qay Qaj Qaa QJ.
Import QG Qae Qat QaC Qax Qao Qa3 QdP QbFY QNm QcB QdC Qgl Qgi QhM Qdx Qdt QdG Qa5 Qb8Z Qai Qaf QaH Qau.
Import Qdz QaRr Qdhb Qcfh QbFf Qb8Z QdW8 Qbv8 Qtr Ql7 QaD3 Qo4 Q2j QA4 Qb0.
Open Scope N_scope.
Local Opaque evaluate guestAst source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Definition build:=strlit "build_mpt_indexed".
Definition args key dst:list(exp 64):=[Var Local key;Var Local(strlit "ntx");Var Local dst].
Definition site key dst:=panLang.Call(Some(None,None))build(args key dst).
Definition price:=Eval vm_compute in CountedTrie.ridge_work 8279 Qb7E.set_price EndDigest.price.
Lemma price_eq:price=CountedTrie.ridge_work 8279 Qb7E.set_price EndDigest.price.
Proof. vm_cast_no_check(eq_refl price). Qed.
(* Cut at the first call out of the builder. No callee can re-enter its loop. *)
Definition inner(f:mlstring):bool:=negb(existsb(fun k=>bool_decide(f=strlit k))
 ["build_mpt_indexed";"execute_block";"verify_stateless_new_payload";"payload_header";"main";
 "run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Definition exits(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>negb(inner f)|_=>false end.
Lemma closed:forallb(YaE exits inner)(functions guestAst)=true /\
 excludes_site exits inner builder=true /\
 forallb(YaE Ye2j inner)(functions guestAst)=true.
Proof. repeat apply conj;vm_cast_no_check(eq_refl true). Qed.
Lemma local_n (e s:S):mapped e ->reached builder e ridge s ->
 YaNl s(strlit "n")=YaNl e(strlit "n").
Proof.
intros M Path;destruct(YNI _ _ _ _ Path)as[L|(q & u & f & xs & p & ls & rt & R & Call & Act & L)].
- unfold YaNl;rewrite(YiQ(strlit "n")builder e ridge s eq_refl L);reflexivity.
- destruct closed as(C & Init & Loops).
  pose proof(YaT _ _ C _ _ _ _(proj1 M)Init R)as A.
  assert(Allowed:inner f=true).
  { destruct q;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
    change(negb(inner f)=false)in A;now apply Bool.negb_false_iff in A. }
  pose proof(YN _ _(proj1 M)_ _ R)as Code.
  pose proof(Yeh _ _ Loops _ _ _ _ _ _ Code Act Allowed)as Sub.
  assert(Cp:code(set_locals ls(dec_clock u))=Yi)by exact Code.
  pose proof(YaT _ _ Loops _ _ _ _ Cp Sub(Yac _ _ _ _ L))as Bad.
  change(true=false)in Bad;discriminate.
Qed.
Lemma block_origin(start caller:S)xs0:~In xs0 Yf6f ->code start=Yi ->
 reached QG.entry_call start(panLang.Call(Some(None,None))build xs0)caller ->
 exists block,reached QG.entry_call start(Yh guestFn_execute_block)block /\
 lreach(Yh guestFn_execute_block)block(panLang.Call(Some(None,None))build xs0)caller.
Proof.
intros NotHeader C Path.
assert(Here:YJ(panLang.Call(Some(None,None))build xs0)build xs0)by(split;reflexivity).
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
pose proof(YbVq(functions guestAst)name params pc r(strlit "build_mpt_indexed")xs0 DF A)as Owners.
assert(Table:YaBu build=[strlit "payload_header";strlit "execute_block"])by
(vm_cast_no_check(eq_refl [strlit "payload_header";strlit "execute_block"])).
change(In name(YaBu build))in Owners;rewrite Table in Owners.
destruct Owners as[<-|[<-|[]]].
- assert(B:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)))by
 (vm_cast_no_check(eq_refl(Some([(strlit "si",One)],(Yh guestFn_payload_header,One))))).
 assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
 assert(A0:allcalls build(Yh guestFn_payload_header)=Yf6f)by(vm_cast_no_check(eq_refl Yf6f)).
 exfalso;apply NotHeader;rewrite <-A0;exact A.
- assert(B:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)))by
 (vm_cast_no_check(eq_refl(Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One))))).
 assert(T:pc=Yh guestFn_execute_block)by congruence;subst pc.
 eexists;split;[exact Visited|exact Local].
Qed.
Local Opaque Yi.
Section Count.
Variable start:S.
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w 2701131776.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma trace_cost (s t:S)ds js:block_transactions s t ds js ->
 reached QG.entry_call start YeU s ->N.of_nat(List.length ds)<=heap_rank s.
Proof.
intro Trace;induction Trace;intro At.
- apply N.le_0_l.
- destruct(YcXa _ _ _ _ At H H0)as(Row & Next).
  destruct(iteration_grows start(dec_clock s)u M B U P Row H0)as(Lo & Up).
  pose proof(heap_rank_step s u Lo Up);specialize(IHTrace Next).
  cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Lemma fund (Live:forall s,reached QG.entry_call start ridge s->Ybt6 start s)
 (SetFee:Ycj QG.entry_call start(Yh guestFn_mpt_set)Qb7E.set_price)
 (RootFee:Ycj QG.entry_call start(Yh guestFn_mpt_root)EndDigest.price)
 (entry:S)n limit(Me:mapped entry)(Ae:reached QG.entry_call start builder entry)
 (NumE:Ya entry(strlit "n")(n2w n))(Limit:n<=limit):
 limit<=3932160 ->
 Qdx.YbV entry builder(CountedTrie.ridge_work limit Qb7E.set_price EndDigest.price).
Proof. intro Small.
  assert(Fee:Ycj builder entry builder (CountedTrie.ridge_work limit Qb7E.set_price EndDigest.price)).
  { 
    apply(CountedTrie.ridge_trie_budget limit start).
    - intros st Visit;pose proof(Yn _ _ _ _ _ _ Ae Visit)as SiteG.
      split;[exact(YgXA _ _ 0 M B U P(N.le_0_l _)SiteG)|split;[exact(Live st SiteG)|]].
      unfold QdW9.left;rewrite(local_n _ _ Me Visit),(Ya47 _ _ _ NumE),w2n_n2w.
      change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia.
    - intros st r t i R;exact(SetFee st r t i(Yn _ _ _ _ _ _ Ae R)).
    - intros st r t i R;exact(RootFee st r t i(Yn _ _ _ _ _ _ Ae R)). }
  intros r t i;exact(Fee entry r t i(reached_root _ _)Me).
Qed.
End Count.
Definition both(start:S):=forall key dst,Ycj QG.entry_call start(site key dst)(YI(site key dst)+price).
Theorem covered:covered_starts(fun _ _ s0 k=>both(set_clock k s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ Yjvn(YaI _ _ Qb7E.sharp_set EndDigest.covered))))).
intros input ctxt s0 k(D & Facts & Live & SetFee & RootFee)key dst caller.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
set(start:=set_clock k s0)in *.
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
intros res result cost Path Mc.
destruct(block_origin _ _ (args key dst) ltac:(intros[H|[H|[]]];discriminate)(proj1 M)Path)as(block & At & Lex).
assert(Here:YJ(site key dst)build(args key dst))by(split;reflexivity).
set(xs:=args key dst)in *;set(q:=site key dst)in *;change(YJ q build xs)in Here.
destruct(YgaE input ctxt s0 k block q caller xs D Sites At Lex Here)
as(source & rows & tx & rc & n & top & Pub & Rows & Trail & Tx & Rc & N & _ & _ & Size & Left & Right & Cap & Heap).
destruct(YBI Yd3c(strlit "build_mpt_indexed")YiN(Seq YeU Ygg)rows caller q xs eq_refl Trail Here)as(head & Prefix & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial(seq_left_run YeU Ygg head))as Loop.
destruct(Ydvd head caller YeU Ygg q xs ltac:(change(~In xs[]);auto)Rest Here)as(last & Run & _ & Tail).
pose proof(Ycxm start head M(Yn _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:Ya head(strlit "ntx")(n2w n)).
{ unfold Ya in *;rewrite <-(YiQ(strlit "ntx") (Seq YeU Ygg)head q caller eq_refl Rest);exact N. }
pose proof(Yn _ _ _ _ _ _ Rows Loop)as GlobalLoop.
destruct(YaQ YI YeU head)as(j & Work).
destruct(YhkY head last _ j(YN _ _(proj1 M)_ _ GlobalLoop)Run Work)as(_ & Full).
destruct(Full eq_refl)as(ds & js & Trace & _).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(YlzU _ _ _ _ _ _ Trace Ix Num)as H.
change(YfG(n2w 0))with 9223372036854775808 in H.
unfold YfG in H;rewrite w2n_n2w in H.
change(dimword 64)with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite(N.mod_small n)in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(trace_cost start M B U P _ _ _ _ Trace GlobalLoop)as Rank.
destruct(YglU input ctxt s0 k head D M U P GlobalLoop)as(hp & Ph & Low & High).
assert(Limit:n<=8279).
{ rewrite Count in Rank;refine(N.le_trans _ _ _ Rank _).
  unfold heap_rank,row_bytes;rewrite(Ybsu head hp Ph);change(w2n Yy)with 2952790016.
  transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|apply N.leb_le;vm_cast_no_check(eq_refl true)]. }
assert(Paid:Qdx.YbV caller q(YI q+price)).
{ unfold q,site;apply QcSp.Yiu9;[exact Mc|].
  intros body ls rt En.
  pose proof En as(vs & Args & Look & _).
  change(lookup_code(code caller)(strlit "build_mpt_indexed")vs=Some(body,(ls,rt)))in Look;unfold lookup_code in Look;rewrite(proj1 Mc),builder_decl in Look.
  change(extra.OPT_MMAP(eval caller)(args key dst)=Some vs)in Args;unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in N;rewrite N in Args.
  destruct(FLOOKUP(locals caller)key)as[v|];[|discriminate Args].
  destruct(FLOOKUP(locals caller)dst)as[o|];[|discriminate Args].
  injection Args as <-.
  destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
  lazymatch goal with |- Qdx.YbV ?e _ _=>set(entry:=e)in * end.
  assert(Ae:reached QG.entry_call start builder entry).
  { unfold q,site in Path;eapply reached_child;[exact Path|eapply called_run;exact En]. }
  assert(NumE:Ya entry(strlit "n")(n2w n)).
  { unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
  rewrite price_eq;exact(fund start M B U P Live SetFee RootFee entry n 8279 Mc Ae NumE Limit ltac:(lia)). }
exact(Paid res result cost).
Qed.
End EndIndexed.

Module EndWD.
Import Base Classical words alignment lemmas finite_map alist extra list string mlstring asm panLang panSem panProps Ast SourceSemantics Parameters QT QU QQ QN Qay Qaj Qaa.
Import QJ QG Qae Qat QaC Qax Qao Qa3 QdP QNm QcB QdC Qgl Qgi QhM Qdx Qdt QdG Qa5 QaZ Qai Qaf QaH Qau.
Import Qdz QdW8 Qtr Ql7 QaD3 Qb0 QO1 Qbju Qblb Qblc Qb2 QPU QaL Qad QZ Qfr Qa2U QaNP Qam QcG Qct Qd8 QPi Qd9.
Import Qa8 Qbc6 Qbjv QY QcJ QdB Qbq1 Qbq2 Qbq3 QaM Qa2V Qbq4 Qgu Qabq Qdf QdW3 QdgK QaP Qd3 QmQ QcCQ Qab Qb8Z QbB.
Import QcR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition init:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YaeR YKl).
Definition mark(p:prog 64):=match p with Seq(panLang.Call _ f[_;Var Local n;_])_=>
 bool_decide(f=strlit "build_mpt_indexed" /\ n=strlit "nwd")|_=>false end.
Lemma route:unique_route[declaration_tail;seq_second]mark init YKl.
Proof.
cbn[unique_route init descend];unfold Ypz,YAm;repeat match goal with |- _ /\ _=>split end;
 lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end.
Qed.
Lemma spent(s t:S)hp j n:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->
evaluate(YaeR,s)=(None,t) ->w2n hp+64*(n-j)<=w2n Yy.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> hp j M H Cap I Nn Le Bound Run.
change(evaluate(While(Yakz "nwd")YaEZ,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YlNM s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as <-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
lia. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaEZ,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfQ YaEZ eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YkVY(dec_clock s)z hp M H Cap Step)as(top & T & Grow & Lim).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybl(strlit "nwd")YaEZ eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(YhS(strlit "i")YaEZ 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step,word_add_n2w in Iz.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
pose proof(IH(clock z)ltac:(lia)z eq_refl top(j+1)(YP _ _ _ _ Step M)T Lim Iz Nz ltac:(lia)Bound Run);lia.
Qed.
Lemma limit(start rows:S)n:mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YKl rows ->Ya rows(strlit "nwd")(n2w n) ->n<=2^32 ->n<=3932160.
Proof.
intros M B U P Hit Num Small.
destruct(Ye9 _ _ _ _ _ _ route(proj1 M)Hit)as(e & At & q & h & [= <-] & First & r & z & [= <-] & Second & _ & ->).
assert(Ix:Ya h(strlit "i")(n2w 0)).
{ unfold init in First;inversion First;subst;try(match goal with H:eval _ (panLang.Const _)=_ |- _=>injection H as <- end);reflexivity. }
assert(Run:evaluate(YaeR,h)=(None,rows))by(inversion Second;subst;assumption).
assert(Nh:Ya h(strlit "nwd")(n2w n)).
{ unfold Ya in Num;rewrite(Ybl(strlit "nwd")YaeR eq_refl _ _ _ Run Logic.I)in Num;exact Num. }
pose proof(reached_child _ _ _ _ _ _ At First)as A.
pose proof(reached_child _ _ _ _ _ _ A(seq_left_run YaeR YKl h))as L.
destruct(YhoN start h 0 M B U P(N.le_0_l _)L)as(hp & fp & sp & (H & _) & Low & Cap & _).
pose proof(spent h rows hp 0 n(path_mapped _ _ _ _ M L)H Cap Ix Nh ltac:(lia)Small Run)as Bound.
change(2701131776<=w2n hp)in Low;change(w2n Yy)with 2952790016 in Bound;lia.
Qed.
Definition wd:list(exp 64):=[Var Global YU0;YkL(strlit "pl")56;Var Local(strlit "wroot")].
Definition call:=panLang.Call(Some(None,None))EndIndexed.build wd.
Definition price:=Eval vm_compute in CountedTrie.ridge_work 3932160 Qb7E.set_price EndDigest.price.
Theorem covered:Yjj call(YI call+price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YaIa(YaI _ _ Yjvn(YaI _ _ Qb7E.sharp_set EndDigest.covered)))))).
intros input ctxt s0 k(D & Facts & (_ & _ & _ & _ & _ & Arrays & Withdrawals & _) & Live & SetFee & RootFee)caller r result cost R Mc.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
set(start:=set_clock k s0)in *.
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
destruct(EndIndexed.block_origin _ _ wd ltac:(intros[Bad|[Bad|[]]];discriminate)(proj1 M)R)as(block & At & Path).
assert(Here:YJ call(strlit "build_mpt_indexed")wd)by(split;reflexivity).
assert(Which:Some wd=List.nth_error YZl 2)by reflexivity.
pose proof(Arrays Sites)as Values0;pose proof(Withdrawals Sites)as Prefix.
destruct(YfVv input ctxt s0 k block call caller D Sites At(Yac _ _ _ _ Path))
as(rows & arr & n & hdr & mark & Hit & Ptr & Count & Bound & Front & Room & Cap & Order & Key & Alloc & Values & en & si & pl & _ & _ & _ & _ & Cnt & Si & Obj & Fits).
pose proof(YeeS block caller call wd si pl Si Obj Path Here)as Pl.
pose proof(limit start rows n M B U P Hit Count Bound)as Small.
set(frame:=Yaaf pl arr mark n).
assert(Geometry:forall a,cells(Y5m arr mark n)a ->w2n arr<=w2n a /\w2n a+8<=w2n mark).
{ intros a(j & J & [->| ->]);unfold YpN;rewrite Yq by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YiFA start block caller call wd mark frame M(Yad _ _ _ D)Sites At Path Here Alloc Below Held)
as(mid & bo & Reach & Tail & Bo & Before & Fl & F).
destruct(YiFq start mid caller call wd bo frame M(Yad _ _ _ D)Sites(Yn _ _ _ _ _ _ At Reach)Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t & Next & To & Bt & Ft & V).
assert(Preserved:holds frame(memory caller)).
{ pose proof(Yn _ _ _ _ _ _ Reach Next)as ReachT.
destruct(YBI(YuD(strlit "txroot"))(strlit "build_mpt_indexed")YaW tx_root_allocation t caller call wd eq_refl To Here)as(s & Cut & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Cut))as Step.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ At ReachT)as AtT;pose proof(Yn _ _ _ _ _ _ AtT Step)as AtS.
destruct(YktV start s caller call wd Cs AtS Rest Here Which)as(owner & Owner & Local).
destruct(YlEt t s(w2n bo+88) (YN _ _ Cs _ _ AtT)Ft Step)as(hp & H & Low & HpCap).
pose proof(Prefix block t s call caller wd bo pl arr n mark At Path ReachT Cut Rest Here Which Pl Ptr Bt Ft Room Before Below V)as F0.
destruct(YhQN input ctxt s0 k block call caller wd pl D Sites At Path Here Pl)as(Front2 & Key2).
apply(YiFz input ctxt s0 k owner s call caller wd hp(Yaaf pl arr mark n)
D Sites Values0 Owner Local Rest Here Which H HpCap);[|exact F0].
intros a Cell;destruct(YlNJ start pl arr mark n Front2 Key2 Fits Room a Cell)as(F1 & K & Old).
split;[exact F1|split;[exact K|lia]].
 }
destruct Preserved as(_ & CountWord & _).
assert(Paid:Qdx.YbV caller call(YI call+price)).
{ unfold call;apply QcSp.Yiu9;[exact Mc|].
intros body ls rt Enter.
pose proof Enter as(vs & A & Look & Tick).
change(extra.OPT_MMAP(eval caller)wd=Some vs)in A;unfold wd in A.
assert(ReadEx:exists value,eval caller(YkL(strlit "pl")56)=Some value)by(cbn[extra.OPT_MMAP]in A;destruct(eval caller(Var Global YU0));[|discriminate A];destruct(eval caller(YkL(strlit "pl")56))as[v0|]eqn:Hv0;[exists v0;reflexivity|discriminate A]).
destruct ReadEx as(value & Read).
destruct(Yhm _ _ _ Read)as(w & ->).
destruct(YJV _ _ _ _ Read)as(x & X & W).
unfold Ya in X;rewrite Pl in X;injection X as <-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold Yj in W;rewrite CountWord in W;injection W as <-.
assert(opt_mmap3:forall (A0 B0:Type)(f:A0->option B0)(x0 y0 z0:A0)(a0 b0:B0)(vs0:list B0),f x0=Some a0 ->f y0=Some b0 ->extra.OPT_MMAP f[x0;y0;z0]=Some vs0 ->exists c0,extra.OPT_MMAP f[x0;y0;z0]=Some[a0;b0;c0])by(intros A0 B0 f0 x0 y0 z0 a0 b0 vs0 X0 Y0;cbn[extra.OPT_MMAP];rewrite X0,Y0;destruct(f0 z0)as[c0|];[intros _;exists c0;reflexivity|discriminate]).
destruct(opt_mmap3 _ _(eval caller) (Var Global YU0) (YkL(strlit "pl")56) (Var Local(strlit "wroot"))_ _ _ Ptr Read A)as(out & Args).
destruct(YpR caller _ _ _ _ _ _ _ _ _(proj1 Mc)builder_decl Enter Args)as(Body & Bind);subst body;subst ls.
assert(Eq:price=CountedTrie.ridge_work 3932160 Qb7E.set_price EndDigest.price)by(vm_cast_no_check(eq_refl price)).
lazymatch goal with |- Qdx.YbV ?e _ _=>set(entry:=e)in * end.
assert(NE:Ya entry(strlit "n")(n2w n))by reflexivity.
rewrite Eq;refine(EndIndexed.fund start M B U P Live SetFee RootFee entry n 3932160 Mc _ NE Small (N.le_refl _)).
unfold call in R.
eapply reached_child;[exact R|eapply called_run;exact Enter]. }
exact(Paid r result cost).
Qed.
End EndWD.

