From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0001 ProofBatch0034 ProofBatch0044 ProofBatch0039 ProofBatch0020 ProofBatch0041 ProofBatch0043 ProofBatch0019 ProofBatch0018 ProofBatch0024 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0128 ProofBatch0139 ProofBatch0159 ProofBatch0035 ProofBatch0023 ProofBatch0026 ProofBatch0025 ProofBatch0046 ProofBatch0012 ProofBatch0069 ProofBatch0156 ProofBatch0002 ProofBatch0054 ProofBatch0006 ProofBatch0153 ProofBatch0152 ProofBatch0137 ProofBatch0062 ProofBatch0059 ProofBatch0053 ProofBatch0090 ProofBatch0162 ProofBatch0160 ProofBatch0158 ProofBatch0014 ProofBatch0157 ProofBatch0155 ProofBatch0004 ProofBatch0010 ProofBatch0005 ProofBatch0003 ProofBatch0161 ProofBatch0021 ProofBatch0067 ProofBatch0009 ProofBatch0028 ProofBatch0011 ProofBatch0029 ProofBatch0040 ProofBatch0060 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0037 ProofBatch0038 ProofBatch0058 ProofBatch0032 ProofBatch0008 ProofBatch0051 ProofBatch0072 ProofBatch0036 ProofBatch0070 ProofBatch0079 ProofBatch0073 ProofBatch0064 ProofBatch0081 ProofBatch0052 ProofBatch0095 ProofBatch0113 ProofBatch0151 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0063 ProofBatch0022 ProofBatch0045 ProofBatch0065 ProofBatch0084 ProofBatch0093 ProofBatch0089 ProofBatch0092 ProofBatch0066 ProofBatch0125 ProofBatch0138 ProofBatch0123 ProofBatch0134 ProofBatch0129 ProofBatch0099 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0091 ProofBatch0077 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0086 ProofBatch0132 ProofBatch0061 ProofBatch0144 ProofBatch0130 ProofBatch0078 ProofBatch0076 ProofBatch0074 ProofBatch0115 ProofBatch0114 ProofBatch0085 ProofBatch0135 ProofBatch0118 ProofBatch0141 ProofBatch0147 ProofBatch0075 ProofBatch0148 ProofBatch0149 ProofBatch0111 ProofBatch0049 ProofBatch0117 ProofBatch0088 ProofBatch0050 ProofBatch0127 ProofBatch0105 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0104 ProofBatch0124 ProofBatch0131 ProofBatch0101 ProofBatch0097 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Basic Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Parameters Observations SourceAllocation.
From InitE.Baseline Require Submission.
From Stdlib Require List Lia Relations ZArith.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdXO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl Qv6 QrC Quc QMv QWd.
Open Scope N_scope.
Import QcJ QbL.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qcb SiteTracker.
Import QdXN.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Import QdSQ QdSW QdSX QdSV QdSY QdXN.
Theorem withdrawal_phase:phase_ok Withdrawals QdXN.withdrawal_cost.
Proof.
change(YjL wb withdrawal_cost).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))) (Yab _ _(Yab _ _(Yl1A Ycn Yei)(Yl1B Ycn Yei)) (Yab _ _(withdrawal_create_price Ycn Yei)(withdrawal_merge_price Ycn Yei))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)sys r t j Root Ms.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(Ykz7 input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yef in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:YbZ wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkMe(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(Yx6(Ycw 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior) (Price sys Root)Budget r t j).
Qed.
End Facts.
Eval vm_compute in QdXN.withdrawal_cost.
End QdXO.
Module QdXP.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdOj QdOo QdQC QdSP QdQm QdSc QdSd QFv FrameIterationWork QJ QcR Qej.
Open Scope N_scope.
Import QdWj QdPd QdPc QdWk.
Import QdWm QdXI QdXL QdXN QdXO.
Definition YlAH:=replaced Yl9c Transactions both_transactions_price.
Lemma YlAI:YMp YlAH.
Proof. exact(YEK _ _ _ Yl9d(YlAE(Ykrv Yl9Z Yl16)sharp_blob_price)). Qed.
Definition union_phases:=replaced(replaced(replaced YlAH SystemCall small_system)Requests QdXL.requests_price)Withdrawals QdXN.withdrawal_cost.
Lemma union_phases_ok:YMp union_phases.
Proof.
refine(YEK _ _ _ _(QdXO.withdrawal_phase Ycn Yei)).
refine(YEK _ _ _ _(QdXL.requests_phase(Ykrv Yl9Z Yl16)sharp_blob_price Ykvm precise_builder_ok)).
exact(YEK _ _ _ YlAI(small_system_phase(Ykrv Yl9Z Yl16)sharp_blob_price Ykvm precise_builder_ok)).
Qed.
Definition union_quote:=QdOj.clock_quote(Ykp5(YhyQ union_phases)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YYf baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl9Y _ union_phases_ok). Qed.
Print lowered_bound.
Import List.
Import ListNotations.
Open Scope N_scope.
Definition YlAJ(p:prices):=List.map(fun ph:phase=>(ph,p ph)) [Oversized;Main;Merkle;Attempt;Init;Header;Block;Transactions;PayloadTrie;SystemCall;Withdrawals;Requests;AccessList;AccessCheck;StateRoot].
Eval vm_compute in YlAJ union_phases.
Eval vm_compute in(YhyQ union_phases,both_iteration_flat,small_flat,small_entry,QdWn.joint_frames_total,system_flat).
End QdXP.
Module QdXQ.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo QcJp QcJq QcJv.
Import finite_map alist.
Import QcJn QcJp QcJw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Import QdIf QdV1.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YBH vs)v k ->kr v w' k.
Definition account_turn:N:=9000010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdIf.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- YkMO _ _ _ _=>unfold YkMO;cbv beta iota end.
Ltac wstep::=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk::=repeat first[third|match goal with|- Yhxq _ _ _ _=>unfold Yhxq;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w k) ->goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgM w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ inside(YgM w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
pose proof(YhxW _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:Yhxp _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YhxV in R;pose proof(YhxU _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h -> (forall k,k<=h+400*(rows_cap+1) ->kx k) -> (forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yoj va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yoj va vt vr vi vc vs/\ laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
pose proof(Yhxs _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QcJg.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite Yhxu in R;pose proof(Yhxr _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=Yzm ->a<=h -> (forall k,k<=h+Yv6*(Yzm+1) ->kx k) -> (forall i total' w' k,k<=h+10+Yv6*Yzm ->kn((strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yoj(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=Yzm/\a0<=h+Yv6*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold Yzm;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdIf.count_table,list_table,Yoj;reduce.
split;[apply Hx;unfold after,Yv6,Yzm,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold Yzm,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=Yzm)by lia.
assert(Ei:=step_word i ltac:(unfold Yzm,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,Yzm,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yv6,Yzm,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,Yzm,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yv6,Yzm,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yv6,Yzm,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yv6,get_price,Yzm,rows_cap in*;split;lia].
+apply Hn;unfold after,Yv6,Yzm,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*Yzm+account_rate*(Yct+100)+2*account_cap.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=Yzm ->a<=h -> (forall k,k<=h+few_encode_cap ->kx k) -> (forall i p w' k,k<=h+few_encode_cap ->kn(YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 3) (YSO p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i p:word 64,l0=YSO p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=Yzm/\ (p=p0 \/w2n p0<=w2n p<=Yct+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold Yzm;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdIf.count_table,list_table,YSO,Yoj;reduce.
assert(Gap:w2n p-w2n p0<=Yct+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*Yzm)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QcJg.signed_true i _ ltac:(unfold Yzm,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=Yzm)by lia.
assert(Ei:=step_word i ltac:(unfold Yzm,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YBH in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Yct in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,Yct in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold Yct in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,Yct in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yv6*(Yzm+1)+2*far_sort_cost+10*YMd.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,far_sort_cost,Yv6,Yzm,rows_cap,get_price,YMd,account_turn,account_cap,account_base,account_rate,slot_rate,Yct in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgM w(t+n2w 24)%w)<=Yzm) -> (forall k,k<=few_tail_cap ->kx k) ->goes count_table 150 list_tail[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdIf.count_table,list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[list_tail guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgM ?v a=YgM w a,B:forall x,Ydc x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>assert(Few:w2n(YgM v(t+n2w 24)%w)<=Yzm)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold YSO,Yoj,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
Eval vm_compute in few_tail_cap.
End QdXQ.
Module QdXR.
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
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds Qg3.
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
Import QN QT QU Qaa Qbe Qf0 QZ Qag QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qkk QG.
Import QN QT QU QZ Qaa QQ Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QeS QwW QcJN.
Import QZ7 Qau.
Import QcJQ.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QcJc QH7 Qag QJ.
Import QrN Qrl QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo QcJp QcJw QKR Qn0 Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdO Q0F QdId QdIe QdIf.
Local Definition sourceBase:N:=2701131776.
Import QdIg QdIi QdIj QdV1 QdXQ.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached list_tail s(Yh guestFn_bal_encode_account)en ->returned_at(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")QdXQ.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdIh.specs_ok list_tail s count_table.
Proof. intros A;refine(QdIh.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdIh.YkMS _ _ _(QdIf.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab(YDs 24)) ->Ybq s list_tail few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le);rewrite YkMM in Le.
destruct(Yhso F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdIj.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgM;rewrite<-Wm;unfold Yl in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24: (forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Yqa X en hp acc rows R out Q ->YA3 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yo r8) ->Yl en bs 24=Word(Yo r24) ->YaB en hp r8 ->YaB en hp r24 ->Yaw r8=20 ->Yaw r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->Yl en(Yo r8)24=Word c8 ->w2n c8<=scan_limit ->Yl en(Yo r24)24=Word c24 ->w2n c24<=scan_limit ->Ybq en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJx.YhyD in*;unfold QcJx.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply YkMK.
apply YQx;intros sr E1.
pose proof(QcJx.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yo r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJx.one_shape _ _ _ E1)))as At1.
apply YQx;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJx.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yl en(Yo r24)24)=ValWord c24);refine(Yhup _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply YQx;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YOC X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yo r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Yr1;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YhwA X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJx.YhyC in*;apply YQx;intros ar E5.
pose proof(QcJx.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yo r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJx.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yl s4(Yo r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yo r8)88)by(unfold YV,YIi,Yr5;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YOC X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yo r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yl s5(Yo r8)24=Word c8)by exact Head.
clearbody s5;apply Yr1;[apply YkMJ|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Yr1;[apply YkMJ|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YF2 _ _ _ _ A6)as(c6&E6& ->);destruct(YF2 _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yhup _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YOC X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yo r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Yr1;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YhwB X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkMI;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(YkMR X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End QdXR.
Module QdXS.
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
Import Parameters.
Import QN QT Qbe Qf0 QaZ QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import QZ7.
Import QcJQ QcJR.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QdV6 QdV7 QdV3 QdV0 QcJc QdV8 QdXR.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yhuc s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgM:=eapply(YhvI s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut].
Local Ltac u256_at:=eapply(YhvK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvg;discriminate|eapply(Yhvp s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YHS:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvZ;known).
Local Ltac add_step:=add_width.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(Yl56 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(Yl53 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl);inside.
Local Ltac vsq T:=eapply(Yl54 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply YhvP;first[apply Yhuu|known]).
vb ltac:(vi)ltac:(eapply YhvW;known).
vsq ltac:(eapply t_call;eapply Yhvb;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(Yl57 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yl58 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YhvD;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yhv8).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv); [refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside] |refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
YHS. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YHS. }
{ inside. }
YHS. }
{ inside. }
vb ltac:(vi)ltac:(eapply YhvP;first[apply Yhvh|known]).
eapply(Yl55 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yl5D s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YhvD;known).
bind_with ltac:(eapply(Yhw2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. YHS. }
{ inside. }
vb ltac:(vi)ltac:(eapply YhvD;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(Yhw2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)small_account account_mark Y6Q eq_refl YQl);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yhtv X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
End QdXS.
Module QdXT.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QdV1.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:= [(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q); (strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=Yct+60 ->w2n cs0=w2n r+9 ->a<=h -> (forall k,k<=h+item_rate*(Yct+200) ->kx k) -> (forall j cs w1 w' k,w2n r+9<=w2n cs<=Yct+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=Yct+100/\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold Yct in*;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,Yct in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdXT.
Module QdXU.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QdV1 QdXT.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
*sums;unfold Yct in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=Yct+41)by(sums;unfold Yct in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdXU.
Module QdXV.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QdV1 QdXT QdXU.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:= [(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h -> (forall k,k<=h+read_rate*(read_limit+1) ->kx k) -> (forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=read_limit/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in*;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,read_limit in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,read_limit in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold Yct in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200) ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,Yct in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdXV.
Module QdXW.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QdV1 QdXT QdXU QdXV.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<Yct ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=Yct+9 ->inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=Yct+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold Yct in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold Yct in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold Yct in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold account_out;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<Yct,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YhwG p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qds.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YhwG];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
  Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Yct+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>assert(HP:w2n st9+1<=w2n np<=Yct+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
  Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->w2n p+9<=w2n q<=Yct+50 ->a<=7160000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=Yct+9|- _=>let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
  Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->w2n p+9<=w2n q<=Yct+50 ->a<=7131000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
stage 7140000000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7150000000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7160000000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdXW.
Module QdXX.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QdV1 QdXT QdXU QdXV QdXW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->a<=7070000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop): (forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YOm _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Yct/\w2n st9+1<=w2n p<=Yct+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Yct in*;lia);lia]);assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7070000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdXX.
Module QdXY.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJg QcJh QnR QcJm QcJl QcJn QcJo QcJp QcJq QcJv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Import QcJw QdV1 QdXX QdXQ QdIj QdXR.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdIj.body_ok list_tail s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(Cap u R))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdXY.
Module QdXZ.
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
Import QbT QaP QeQ QT QN QQ Qds Qcn Qfl QcR Qej Qyl Qys QdId Qay QJ QbM QaT Qbi Qat QaE QcJI QcJM QdF0 QcJw QdIe Qcb QcJJ QdER QcC QNJ Qae Qaw Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybq:=(QbT.Ybq).
Import QdIg.
  Import QdXS QdXY QdXR.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybq s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YQx _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->Yk7O caller bs low arr ->Ybq(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMG caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaL]) ->exists r,YaU caller bs row r/\YaB caller hq r/\forall b m,YV r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk4b caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaL]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaL]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qat.Yo r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qat.Yo r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YLV X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yht1 X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA Yei)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkMH start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdGC.YkBt input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yaa _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdXZ.
Module QdXa.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdOj QdOo QdSP QdSd QdSe FrameIterationWork QJ.
Open Scope N_scope.
Import QdPc QdWk.
Import QdXP QdKT QdXZ.
Definition YlAK:=replaced union_phases AccessCheck YkbN.
Lemma YlAL:YMp YlAK.
Proof. exact(YEK _ _ _ union_phases_ok YkbQ). Qed.
Definition YlAM:=replaced YlAK AccessList QdXZ.few_list_literal.
Lemma YlAN:YMp YlAM.
Proof. exact(YEK _ _ _ YlAL QdXZ.access_list_few). Qed.
Definition union_quote:=QdOj.clock_quote(Ykp5(YhyQ YlAM)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YYf baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl9Y _ YlAN). Qed.
Print lowered_bound.
Eval vm_compute in(YhyQ YlAM,QdXZ.few_list_literal).
End QdXa.
Module QdXb.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl Qj2 Qyl QaP QbM QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh Qzl QsE QpK QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QxY QzQ Qzt Qwh Qzw.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:YYE cached.
Proof.
refine(Ykam refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Definition YlAO:N:=Eval vm_compute in match YkdA table_limit Qzl.set_price(over cached)YYw with Some n=>n|None=>0 end.
Lemma YlAP:YkdA table_limit Qzl.set_price(over cached)YYw=Some YlAO/\dead_cost replay<=YlAO.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque YkdA Qzl.set_price over YYw YlAO cached.
Theorem YlAQ:phase_ok StateRoot YlAO.
Proof.
refine(Ya8 _ _ _(Yab _ _ YkMB(Yab _ _ cached_prices_ok(Yab _ _ YkOE(funded_mpt _ YkdO))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)(proj2 YlAP)).
- refine(funded_root_paid replay en table_limit Qzl.set_price YYw(over cached)_(Counts en At _)_ _ _ _(proj1 YlAP)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(reached_trans _ _ _ _ _ _ At As)).
Qed.
Print YlAO.
End QdXb.
Module QdXc.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdOj QdOo QdSP QdSd FrameIterationWork QJ.
Open Scope N_scope.
Import QdPc QdWk.
Import QdXP QdXa QdXb.
Definition YlAR:=replaced YlAM StateRoot YlAO.
Lemma YlAS:YMp YlAR.
Proof. exact(YEK _ _ _ YlAN YlAQ). Qed.
Definition union_quote:=QdOj.clock_quote(Ykp5(YhyQ YlAR)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YYf baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl9Y _ YlAS). Qed.
Print lowered_bound.
Eval vm_compute in(YhyQ YlAR,YlAO).
End QdXc.
Module QdXd.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcn Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qoq Qcg QhT.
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
Import Qbe QT Qap QN QQ Qa7 Qum QbM QcO Qab.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcn Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork Qa8.
Import QAt Qhf Qkw Qoq Qcg QhT QBB QcO QsL Qfo Qtm QIm QH2 QBL QtH QDg QrL QIL QIH QrU QIM QIN QdUI.
Open Scope N_scope.
Local Opaque walk known YbL Yea.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Ybt witness_rate root start p n ->Ybt lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YdS p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):YcM witness_rate root start(Qff.Ybh hot_layers) ->List.Forall(Yb2 lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yel lean_rate(known m sharp_rows)Yea 200 Yyi(hot_rows++Y8I lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n: (forall f args out,known m sharp_rows f args=Some out ->YtU root start f args out) ->List.Forall(Yb2 lean_rate root start)R ->YuJ lean_rate m R split_all=Some n ->Ybt lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Y5E s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YD4(YED lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YED in Q.
destruct(walk_ok lean_rate _ Yea R root start A(YiE root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=YbL Yj0 in YuJ lean_rate m(split_rows m)split_all.
  Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=YbL gs in YuJ lean_rate m(split_rows m)split_all=Some q) ->List.Forall(YaW root start)gs ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Ybt lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Yhp _ _ _ G)_ Check).
unfold split_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YkeT _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yel lean_rate(known m sharp_rows)Yea 200 YE2[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yea(exit_rows m)200[]Ybo.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YiL)].
Lemma revert_exit_checked:YdF(exit_cost(YbL lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using YbL YaI Ybo walk known Yea.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YaW root start)lower_given ->Ybt lean_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yea _ root start(Yhp _ _ _ G) (YiE root start)_ 200%nat _[]_ s(YdT _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yla;[exact(Yhp _ _ _ G)|apply YiE|constructor].
- intros x a v A;discriminate A.
Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->Yyx lean_rate YR revert_exit.
Proof.
intros Sm Given;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Given(Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ hot_environment(Yab _ _ YQL undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(YaW YR s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:YcM witness_rate YR s(Qff.Ybh hot_layers)).
{ intros f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:YcM lean_rate YR s(Qff.Ybh[(dispatch_name,mark_flat)])).
{ apply Ywp.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YQB in D;injection D as _<- _;exact(marked_dispatch _ _ Yj0 mark_flat mark_checked Gm B). }
pose proof(YDH _ _ _ Gm)as Env.
assert(GU:List.Forall(YaW YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdK _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YaW YR s)new_given).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YaW YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdK _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YaW YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+(mark_select+5))eq_refl _).
refine(YPI _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
Qed.
End QdXd.
Module QdXe.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qd9.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QQ QdH QFO QAv QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn QcR Qej Qa2 Qjq Qdx Qcg Qff QHI QsL Qoq QsJ.
Import QsJ.
Open Scope N_scope.
Import ListNotations.
Import Qnv QGP QeW.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qff QdUK QJL.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YLp QG.entry_call(set_clock k s0)rate cheap) ->Yyx rate YR terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR rate s YR dear) ->Yyx rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear terminal YFk(YFk+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Split)(Yab _ _(Yab _ _(Yab _ _ Dear Done)Ykfl) (Yab _ _ Ycn(Ykev _ 3(Yab _ _ Ycn Yei)))))).
intros input ctxt s0 k((D&Rounds) & ((Row&Fin) &Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold Yef in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykeu input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Ykfh 98 cheap dear terminal rate ltac:(lia)Pay(Ykjp input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)Row Fin _ _ _ Fund).
intros s t q Me G;exact(Ykfi s t q Me G).
Qed.
Import QsT Qsa QdUI QdXd QdUJ.
Definition low_total:N:=Eval vm_compute in ledger_total 98 Ykjv done_exit revert_exit YFk(YFk+98).
Theorem low_frames:YkR Yfd ->Yyx lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 Ykjv done_exit revert_exit YFk(YFk+98)).
refine(system_rated_frames _ _ _ _ _ _(done_rate G)(revert_dear YwR G)(finished_dear YwR G));vm_compute;discriminate.
Qed.
End QdXe.
Module QdXf.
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
Import QN QT QaQ QJ QG QaT Qlc QbY QaF1 QiF Qay Qab.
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
Import QN QT QG Qem QeN Qcl Qcn Qfl QJ Qcg Qff.
Import QdOx QdPO Qjq QjS QDY QdKq Qcl Qfl QJ Qv8.
Import Qcn FrameIterationWork QrL Qsp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QFv Qxm QjS QdXe QdUI QdUH QrU Qjq QDY.
Lemma sign_check:YdF(YkgI lean_rate(Yke8 Yj0))YkgP=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkgI Yke8.
Theorem delegation_paid_lower:Ykgy ->covered_starts(fun _ _ s0 k=>Ybt lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)YkgP).
Proof.
intros O;refine(Ya8 _ _ _(Yab _ _ O Yl4O));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YaW(Yh guestFn_set_delegation)s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(YkgN(Yh guestFn_set_delegation)s lean_rate(Yke8 Yj0)_ YkgP(YdT _ _ sign_check)s(reached_root _ _)).
exact(YkeB _ _ _(YDH(Yh guestFn_set_delegation)s Yj0 Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",YkgP)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj Ysn)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yjj Ysn)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(YaW root start)Ysn ->Ybt lean_rate root start(Yh guestFn_run_frames)low_total ->Ybt lean_rate root start(Yh guestFn_set_delegation)YkgP ->YcM lean_rate root start(Ybh low_rows).
Proof.
intros G R D;refine(Ykrg lean_rate root start[] (Yjj Ysn)chain_names(YBK root start Ysn G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(Ywp lean_rate root start[(strlit "set_delegation",YkgP)]_ _ _ _);[refine(Ywp lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Yfud as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(YaW QG.entry_call start)Ysn/\YcM lean_rate QG.entry_call start(Ybh low_rows)).
Proof.
intros A C;pose proof(low_frames(YkhR(Ykgz YR _ _ A)C))as R.
pose proof(delegation_paid_lower(YkhS(Ykgz(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Ya8 _ _ _(Yab _ _(Ykrx A C)(Yab _ _ R D))).
intros input ctxt s0 k(G&Hr&Hd);cbv zeta;pose proof(Ykrr _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdXf.
Module QdXg.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import Qsj QlT Qyj Qaw QGg QFF QSB QvG.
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
Import QG QN QaM QcJ QJ Qab Qaw Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QG QN QJ QaT Qat Qas Qab ProtectedGlobal Qaw QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qcy Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy QFv Qcg Qff QdOx QdPO Qjq QjS Qfl QdLF QdPP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb Qcy.
  Import QdXf QdXJ QdPc QdPd QdJu QCZ QdQA QdQ0 QdWi QdXK QvJ QdUI.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yww sys ->Ybt lean_rate Yww sys YcTh QdXK.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(Ya8 _ _ _ QdXK.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YGH witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",QdXK.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjj system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yjj system_list)system_rows Yww with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yjj system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YZ6(row_price[] (Yjj system_list)system_rows Yww)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yjj Ysn low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(YaW QG.entry_call start)Ysn ->YcM lean_rate QG.entry_call start(Ybh low_rows) -> (forall sys,reached QG.entry_call start Yww sys ->YbZ Yww sys merge_program Y5O) -> (forall sys,reached QG.entry_call start Yww sys ->Ybt lean_rate Yww sys YcTh QdXK.system_builder_literal) ->Ybt lean_rate QG.entry_call start Yww system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(YaW Yww x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt7(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yww x system_list Gl)as E.
assert(Seed:YcM lean_rate Yww x(Ybh system_seed))by exact(YktG _ _ _ _ _ _ _ Ykt8(Builder x Rx) (YktD _ _ _ _ Rx _ _ Rows)).
pose proof(Ykrg lean_rate Yww x[] (Yjj system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Ykrf lean_rate Yww x[] (Yjj system_list)system_rows Yww system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:YjL YFC YE1 ->YK2 ->YktK ->precise_builder ->Yyx lean_rate Yww system_flat.
Proof.
intros G Bl M B;refine(Ya8 _ _ _(Yab _ _(low_lists G Bl)(Yab _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
Definition checked_small:N:=Eval vm_compute in YktM(YkYq system_flat).
Definition tail_small:N:=Eval vm_compute in YktM(YkYp checked_small).
Lemma small_computed:YZ6(YkYq system_flat)checked_small=true/\YZ6(YkYp checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdWi.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QdWi.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjL YFC YE1 ->YK2 ->YktK ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:YjL YFC YE1 ->YK2 ->YktK ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _ Sys u r z j At Mu(YktL _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(YlAF _ u M B U P At));lia.
Qed.
End QdXg.
Module QdXh.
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
Import QU Qab QcL QaM QaX QaE QaQ Qx2 Qat QnT QaCs ProtectedGlobal Qazl Qb0D Qazk Qao Qay Qac.
Import QN QT QG QQ QJ Qem QeN Qcn Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QN QT QG QQ QJ Qem QeN Qcn Qso Qwq QsZ QPV QdJ6 QdJG QdJH QcR Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork QG.
Import QU QcL QQ Qqx QnT Qb0F QaE Qazk Qazl Qb0D ProtectedGlobal Qbn Qao Qay QbM Qbx.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition restore_list:list(mlstring*N):=[(strlit "htab_set",QdVR.YJ9);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match Yda(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:Yda(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=Eval vm_compute in 7+(4+restore_pass)*YbQ.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbQ.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(YkRo++YkRm)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Ydq F(listed restore_list).
Proof.
unfold restore_list;refine(YkRq _ _ _ _ _ _ _ set_declared(QdVR.YWs F)).
refine(YkRq _ _ _ _ _ _ _ del_declared(YFD _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed Yda Yhwr YaI.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YAu,s)=(r,t) ->r<>Some TimeOut ->source_work YA YAu s=Some k ->k<=4+(4+restore_pass)*Yx0 s.
Proof.
intros M E Good W;refine(Yos YA journal_guard journal_body(fun st n=>mapped st/\n=Yx0 st)restore_pass _(Yx0 s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(YdY _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<Yx0 st).
{ destruct(Yapn st v Guard Nz)as(snap&len&S&L&Less);unfold Yx0,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiM journal_body eq_refl(dec_clock st)u _ Run).
+exists(Yx0 u);split;[exact(Yapo(dec_clock st)u v Map Guard Nz Run)|split;[exact(YI _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*Yx0 s.
Proof.
intros M E Good W;change(evaluate(Seq YAu(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YA(Seq YAu(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W;destruct(evaluate(YAu,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaO in W;destruct(Yaz YA YAu s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*Yx0 s);lia.
- rewrite<-YaO in W;destruct(Yaz YA YAu s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*Yx0 s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbQ ->Yx0 s<=YbQ.
Proof. intros N Le;unfold Yx0;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->YbZ QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(YeZy before initial Decl)as(Count&Cap).
destruct(YeZt start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(Year start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(Yeaj start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:YjL(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
Print capped_restore_price.
End QdXh.
Module QdXi.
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
Import QU QZ Qab QaM QaX QaQ Qat QaCs ProtectedGlobal Qao Qay.
Import QN QT QQ QJ Qem QeN Qfl.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN QdJ6 QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork.
Import QU QQ ProtectedGlobal Qao Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QZ QaQ.
Import QbX QaM.
Import QbT Qny QnS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QRM.
Import QdJO.
Definition YlAT:=(strlit "htab_set",QdVR.YJ9)::(YkRo++YkRm).
Lemma YlAU {F}:@Ydq F(listed YlAT).
Proof.
unfold YlAT;refine(YkRq _ _ _ _ _ _ _ QdXh.set_declared(QdVR.YWs F)).
exact YFD.
Qed.
Definition union_step:N:=Eval vm_compute in match Yda(listed YlAT)YkTJ with Some n=>n|None=>0 end.
Print union_step.
Lemma union_step_checked:Yda(listed YlAT)YkTJ=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition YlAV:N:=Eval vm_compute in 100+5*union_counted 3145727.
Print YlAV.
Theorem counted_union_work {F}(s:state 64 F)src count n:mapped s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YxV(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))YkTJ).
assert(Exact:QbT.Ybq s YxV(union_counted(YD3 count))).
{ set(work:=YA loop+(YA loop+union_step)*YD3 count).
replace(union_counted(YD3 count))with(declaration_work YxV(1+(work+2)))by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YD3 count+2)))=14+(4+union_step)*YD3 count);lia).
apply(YWZ YxV s(1+(work+2)));intros cap A.
pose proof(YsQ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGO loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YdY F _ YFD(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaaj entry(strlit "i")(strlit "cap")YkTJ count union_step eq_refl eq_refl eq_refl(@YdY F _ YlAU _ _ union_step_checked)M);unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(YkTR count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
End QdXi.
Module QdXj.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDz Qdo QaN QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM QJ.
Open Scope N_scope.
Import QdK7 Qa8 QcQ QcL QdLG QdLB QRM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCg.
Theorem scan_credit {F} root(start s:state 64 F)count rate:YkZa root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->YdR rate s union_scan(QdXi.union_step+4+60798*YD3 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCg).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=YeS count-YeS i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 QdXi.union_step _ _ _(YD3 count)s A M H _).
- apply Yri;[vm_compute;reflexivity|].
intros x r t k _;exact(@YdY F _ QdXi.YlAU _ _ QdXi.union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiM body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:YeS i<YeS count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiM body Falls _ _ _ B)|].
pose proof(YhI index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YO9 i 1(YeS count)Lt ltac:(rewrite N.add_0_r;unfold YeS;apply N.mod_lt;discriminate))as Step.
exists(YeS count-YeS(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybg bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdXj.
Module QdXk.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ Qny QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAa Qef QVb.
Import Parameters.
Import QnC Qat Qcg QbM Qay QJ.
Open Scope N_scope.
Import QdK7 Qa8 QdLG QdJO QRM QbT.
Import lemmas.
Import QdXj QnS Qad.
Definition union_allowance n:=QdXi.union_step+14+60798*n+12*(1+w2n Yy).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->YkZa YxV s ->Ya s(strlit "src")src ->Yl s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YxV(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=QdXi.union_step+4+60798*n+12*(1+w2n Yy)).
replace(union_allowance n)with(declaration_work YxV(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=QdXi.union_step+14+60798*n+12*(1+w2n Yy));unfold work;lia).
apply(YWZ YxV s(1+(work+2)));intros cap A.
pose proof(YsQ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGO union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@YdY F _ YFD(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YxV s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:YdR 12 entry union_scan(QdXi.union_step+4+60798*YD3 count)).
{ apply(scan_credit YxV s entry count 12 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(YkTR count n Le Small).
destruct H as(low&Floor);pose proof(YkUq low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import Q2U Qat Qek QoC QmI Qa9 QQ QG QJ Qab Qac QU Qad Qae QT QN QaJ QVb Qok QnC Qap Qef.
Import QdLI.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial YxV s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src rows ->Yaw src=Yaw dst -> (forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB s hp dst ->Ydn s hp owns(dst::rows) ->Yl s(Yo src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->QbT.Ybq s YxV(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yo src)count n(path_mapped _ _ _ _ M R)_(Ykhx initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdXk.
Module QdXl.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ Qae QJ Qaf QQ QY QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QU QJ Qef.
Import alignment.
Import Q2U QaJ.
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
Import QN QT QU QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QaZ QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ QbE QEH QO7 Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qe0 Qc69 Qb9j Qb9g Qb9h Qwm QpZ Qok QatH QWI QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Import SiteTracker QY Qaq QdXk QdLK QbT.
Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock s)) ->code s=Yi ->Yh7 s hp owns bs ts arr old others ->List.In off YT1 ->YJ(Yy3 off)(strlit "htab_union_into")args ->QJ.entry_call s(strlit "htab_union_into")args union_code ls rt ->QbT.Ybq(set_locals ls(dec_clock s))union_code(union_allowance inner_limit).
Proof.
intros M Root C T Off(_& <-)En.
destruct(YkiG off Off)as(bspec&tspec&Ib&Ob&It&Ot&Wd&_).
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
destruct(Ybv s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YZf s _ bs off(Yo dst)Bs(conj Dd Sd)),(YZf s _ ts off(Yo src)Ts(conj Ds Ss))in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Fen:Yj en=Yj s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yo dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yo src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yj en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yaw src=Yaw dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
destruct(Ykhz s hp owns bs ts arr _ others src T Isrc)as(n&Cell&Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Ya en(strlit "src")(Yo src) ->Ya en(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp owns bs ts arr old(o1++dst::o2) ->Yl en(Yo src)24=panSem.Word n ->w2n n<=inner_limit ->QbT.Ybq en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YkiE q=true ->lreach merge_program x q c -> (exists off,List.In off YT1/\q=Yy3 off/\ forall args ls rt,YJ q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->QbT.Ybq(set_locals ls(dec_clock c))union_code(union_allowance inner_limit)) \/exists y,reached merge_program x Yuo y/\YkiI owns bs ts arr others y/\lreach Yuo y q c.
Proof.
intros M At T N L.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkiF(YkiI owns bs ts arr others)initial(YkiJ initial owns bs ts arr others M)Yuo YT1 x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QdXl.
Module QdXm.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal Qay QbM.
Import Qax1 Qa9 Qat QaJ Qbh QT QU QQ QN Qha Qab QaT QJ Qau Qax2 QKz Qef Qax5.
Import SiteTracker.
Import Qawz QiN QaQ.
Import Qpa.
Import QG QbX QaM QbT Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import Qab QaM QaX QaQ Qat QaCs.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
Import QbY QdJG QdJI Qhj FrameIterationWork QG.
Import QU QQ ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qax1 Qa9 Qat QaJ Qbh QT QU QQ QN Qha Qab QaT QJ Qau.
Import Qax2 QKz Qef Qax5.
Import SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QaQ.
Import Qpa.
Import QG QbX QaM.
Import QbT.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qau Qat QJ QQ QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qau QaT Qat QU QJ Qef.
Import alignment.
Import QaJ.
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
Import QN QT QU QQ QaQ QiF Qef QJ Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP.
Import Qau Qkb QNJ Qa9 Qat QaT QaX QJ.
Import Qsd Qe0 Qb9g Qb9h Qb9f Qax5 QWI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXk QdXl.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf3N owns bs ts arr o b key src(Yj u2) ->evaluate(miss_arm,u2)=(None,w2) ->forall locals2 dw,mapped initial ->reached QG.entry_call initial union_code(set_locals locals2(dec_clock w2)) ->FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->FLOOKUP locals2(strlit "src")=Some(ValWord src) ->QbT.Ybq(set_locals locals2(dec_clock w2))union_code(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YRh,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf3Q x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf3g x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcE x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YD in Cw;lia. }
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybl x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf3f w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YH6 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhr w1(Yo rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(Y50 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ys0 x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiB w1(Yo qt)key)by(apply(YeGj x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YEv w1 rb)by exact(Y0i x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf3e w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
set(old':=pre++Yd7 rb new::post).
assert(ReadyD:YaB fs stop dst).
{ apply(Ys0 w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Ykhz fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n&Cell&Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdXm.
Module QdXn.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal Qay QbM.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT Qaq QJ Qef Qax5 Q56.
Import SiteTracker.
Import Qax9 Qax8 QiN QZ QaQ.
Import QbC.
Import QG QFU QbX Qvg QaM QbT QaN QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import QFU QZ Qab QaM QaX QaQ Qat Qaq QaCs.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
Import QbY QdJG QdJI Qhj FrameIterationWork QG.
Import QU QaN QQ ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT Qaq QJ.
Import Qef Qax5 Q56.
Import Qvg SiteTracker.
Import Permutation.
Import Qax9 Qax8.
Import lemmas.
Import QiN QZ QaQ.
Import QbC.
Import QG QFU QbX Qvg QaM.
Import QbT QaN.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QZ QJ QQ QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qdb QaT Qat QU QJ Qef.
Import alignment.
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
Import QN QT QU QQ Qdb QaN QaQ QiF Qef QJ Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP QZ.
Import Qvg Qkb QNJ Qa9 Qat QaT QaX QJ.
Import Qe0 Qax9 Qax8 Qb9g Qb9h Qb9f Qax5 Qoj QWI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9c QZ QFU Qvg QbX Q56 QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXk QdXl QbC QdXm QdPP.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YKV owns bs ts arr o b(Yj s) ->lreach YS6 s site c ->YJ site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->QbT.Ybq(set_locals ls(dec_clock c))union_code(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YS6 in At.
destruct(Qe0.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeH0 s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeH2 _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yj u0=Yj en)by exact(YCM(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9e.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf3Q x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf3P x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf3O x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Yf36 en ow Src)by exact(Yf38 x0 en ow Src Dm Mm Iv).
destruct(Yf3J en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeGy eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf3N owns bs ts arr o b key src(Yj u)).
{ destruct(Yf3Q en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf3R en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YHK in Reach.
destruct(Qe0.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf3T u _ _ _(proj1 Mu)A)as(-> &bw' &key' &Lbw&Ek&Lt2&Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yj g0=Yj eg)by exact(Ysl eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YIa m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold Y7H in Rest.
destruct(Qe0.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YI _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yj z2=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y3i by congruence;rewrite Y3i by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y3i by discriminate;rewrite Yf3X;reflexivity. }
clearbody z2.
destruct(Qe0.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(Yks2 _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(Qe0.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YI _ _ _ _ Br M2)as Mw.
destruct(Yf3U w2 _ _ _(proj1 Mw)Into)as(_&dw&sw&Ldw&Es&Ld&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybg(strlit "s")(If YKP miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.
intros Mi Ren.
change(evaluate(If YKP miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YKP=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YKP;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(Yc5 _ _ _ _ Br)as(zv&EvalZ& ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as<-.
assert(Edw:dw=val)by(rewrite Yf3X in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>Yo q1)in Ov.
destruct(YZM x0 h owns bs ts arr old others bw Tx Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Values:YmE x0 bw P).
{ pose proof(Yf3K x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:YmE eg bw P)by(apply(Yf3V x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YHP eg g0 _ Run2)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YJ0 eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q&Iq&Aq2&Bq&Rq2) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(Ykhz x0 h owns bs ts arr old others qs Tx Iqs)as(n&Cell&Le).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite<-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st)in*end.
assert(Fx0:Yj en2=Yj x0)by(change(Yj z2=Yj x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(inner_credit initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq2 Tx _ Le).
+unfold Ya;rewrite Aqs;exact Lsrc.
+unfold Ya;rewrite Aq2;exact Ld.
+change(Yl(Yj en2) (Yo qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdXn.
Module QdXo.
Import QaX QaCs.
Import Qem QeN Qso Qwq QsZ QMv QPV QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal QbM.
Import Qa9 Qat QT QQ QN Qha Qab QaT QJ Qaf QY Qef Qax5.
Import SiteTracker.
Import QiN QaQ.
Import Qac.
Import QG QbX QaM Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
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
Import Qaf Qab QaM QaX QaQ Qat QaCs Qac.
Import QN QT QJ Qem QeN Qso Qwq QsZ QMv QPV QdJH Qfl.
Import QbY QdJG QdJI Qhj QY FrameIterationWork QG.
Import QQ ProtectedGlobal QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QQ QN Qha Qab QaT QJ Qaf QY.
Import Qef Qax5.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import Qac.
Import QG QbX QaM.
  Import Qaso Qj2.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QJ Qaf QQ Qac QY QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 QaT Qat QJ Qef.
Import alignment.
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
Import QN QT QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP.
Import QaZ Qkb Qa9 Qat QaT QaX QJ.
Import Qe0 QdLE Qb9d Qc68 Qb9j Qb9g Qb9h Qb9f Qwm QpZ Qax5 QWI QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9i QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXk QdXl QdXn QdPP.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow ->YbZ merge_program x union_code(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Yki9 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkiD x u L)|].
assert(Ns:YkiE site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En Root)|].
destruct(Yks6 initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(Yy3 off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(Yki1 _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Yks5 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb9i.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(reached_trans _ _ _ _ _ _ Ry(reached_trans _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YN _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 Yks7)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YKV owns bs ts arr o b(Yj st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Ys6 _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhVA merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf3a initial owns bs ts arr _ _ M(Qb9h.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)) (dec_clock a)z r(reached_trans _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf3E e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf3E e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(Ykhw _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(reached_trans _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
*rewrite(Yf3E e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf3E e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End QdXo.
Module QdXp.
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
Import QU Qab QaM QaX QaQ Qat QaCs ProtectedGlobal Qao Qay.
Import QN QT QQ QJ Qem QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QN QT QQ QJ Qem QeN Qso Qwq QsZ QPV QdJ6 QdJG QdJH Qfl.
Open Scope N_scope.
Import QbY QdJG QdJI QdJO Qhj Qa8 FrameIterationWork.
Import QU QQ QdIz ProtectedGlobal Qao Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QU QQ QN Qha Qab QaT QJ.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QbX QaM.
Import QbT QnS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation listing:=(listed(YkRo++YkRm)).
Import QkT Qaso QRM Qj2.
Open Scope N_scope.
Import QdLF.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
  Definition merge_callee(x:N)(f:mlstring):option N:=if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else if decide(f=strlit "htab_set")then Some 6349299548827 else None.
Definition merge_step:N:=7605162226600.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->f<>strlit "htab_set" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N S;destruct(decide _)as[E|_];[contradiction|].
do 3(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]).
destruct(decide _)as[E|_];[contradiction|discriminate].
Qed.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:YbZ merge_program s YxV n ->@Yhi F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YxV).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YxV,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;exact Sites.
- destruct(decide(f=strlit "htab_set"))as[->|S].
+vm_compute in D;injection D as<- <- <-.
change(Some 6349299548827=Some k)in P;injection P as<-.
exact(Ydr _ _ _ _(QdVR.YWs F)).
+exact(Ydr _ _ _ _(YFD _ _ _ _ _ D(merge_listing f k _ P N S))).
Qed.
Lemma price_round:YbZ merge_program s YxV n ->YbZ merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YP2 merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:YbZ merge_program s YxV n ->outer_entries s M ->YbZ merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:QbT.Ybq u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in*.
assert(Exact:QbT.Ybq u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)])) (Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish))) ((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+ (1+((YA(While merge_guard merge_round)+(YA(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YkTS;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YkTS;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGO _ finish _ 2 x Mx);[|exact(@YdY F _ YFD finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye63 c)Le)].
refine(@Ye64 F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(price_round Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YA(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->YbZ merge_program s YxV n ->outer_entries s M ->QbT.Ybq s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YS4;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(price_stage M Sites Outer). }
pose proof(YP2 merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in*;lia.
Qed.
End Budget.
End QdXp.
Module QdXq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qem QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QPV.
Open Scope N_scope.
Import Qay Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF Qac QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QMv QUM QdLF QdPP QdPU.
Open Scope N_scope.
Import QdX1 QdX0 QdTj QdTk QdPV QeN.
Import finite_map.
Import mlstring.
Import QdX3 QWI Qac.
Import words.
Import QdXo QdXk QdXp QdQ8 Qcn QcR Qej QdPc.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YlAW:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma YlAX:priced_merge(union_allowance inner_limit)inner_limit=YlAW.
Proof. vm_compute;reflexivity. Qed.
Theorem YlAY:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->QbT.Ybq s merge_program YlAW).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(system_merge_seeded Ycn Yei))).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&Fc&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(merge_union_credits _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(Yks8 _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_&Outer).
rewrite<-YlAX.
exact(priced_merge_work s(union_allowance inner_limit)inner_limit(path_mapped _ _ _ _ M Site)Un Outer).
Qed.
Definition YlAZ:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yww sys ->YbZ Yww sys merge_program YlAW).
Theorem YlAa:YlAZ.
Proof.
refine(Ya8 _ _ _ YlAY).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print YlAW.
End QdXq.
Module QdXr.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab Qaw Qcy Qb6 QeN Qso Qwq QsZ QPV.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcn QcR Q7t Qe4.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcg Qff QdJ6 QrN QnR QdJs.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJu QdWi.
Local Opaque QdWi.receipt_extra Ym4 YSV.
Import QdPc QdJu QdSd QdPb QdXJ.
  Lemma YlAb(C n:N):Yyx C(Yh guestFn_process_general_purpose_requests)n ->phase_ok Requests(n+C*251658241).
Proof.
intros S;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)S)).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _ Sys u r z j At Mu(YkYh _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(YlAG _ u M B U P At));lia.
Qed.
Lemma YlAc(C n:N):Yyx C(Yh guestFn_process_unchecked_system_transaction)n ->phase_ok SystemCall(n+C*251658241).
Proof.
intros S;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)S)).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkUs _ _ _ _ _ Sys u r z j At Mu(YktL _ u M B U P At)E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C(YlAF _ u M B U P At));lia.
Qed.
End QdXr.
Module QdXs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa7.
  Definition due(mode:N):N:=if mode=? 1 then 875 else 221.
Definition pending(mode:N):N:=if mode=? 1 then 875 else if mode=? 2 then 1096 else 0.
Definition balance(bytes:N)fs mode:=242*bytes+439*chain_work fs+pending mode+221.
End QdXs.
Module QdXt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad Qsg QtU Qa12 Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1 Qa1A Qa19 Qa18 Qa1B QaN Qa7.
  Corollary paid_list_node {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ (YaHN t out next fp sp top fs \/exists f,w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next/\ YaHI t out next fp sp fs top f).
Proof.
intros M Ptr O Chain Owners P Narg E.
destruct(YaHL s t hp fp sp top fs p n out M Ptr O Chain Owners P Narg E)as[Br|(u&final&Frame&Mu&A&Src&Size&G&Mem&Pair)].
- exists(Yac(Yac hp(n2w 272)) (n2w 176));split;[|right;exists(BranchFrame 0);split;[cbn beta iota|exact Br]];destruct O as(_&Heap&_);change(w2n hp<=2952790016)in Heap;pose proof(YaHP hp 272 ltac:(change(w2n hp+272+7<18446744073709551616);lia))as H1;pose proof(YaHP(Yac hp(n2w 272))176 ltac:(change(w2n(Yac hp(n2w 272))+176+7<18446744073709551616);lia))as H2;lia.
- destruct Frame as(Room&Pu&Ou&_&High).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
assert(Ch:witness_chain(memory u) (w2n sp)scratchEnd top fs).
{ eapply(YGZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[Low _];apply High,Low|exact Chain]. }
assert(Own:branch_owners(memory u)top fs(w2n(Yac hp(n2w 32)))).
{ apply(YaHB _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|clear -Room;lia|intros a[Low _];apply High,Low]. }
destruct(YaHO u final(Yac hp(n2w 32))fp sp top fs hp p n out Mu Pu Ou Ch Own A Src Size Pair)as(next&Rise& [Leaf|Ext]).
+exists next;split;[clear -Rise Room;lia|left];unfold YaHN,YaH in*;rewrite G,Mem;exact Leaf.
+exists next;split;[clear -Rise Room;lia|right;exists ExtensionFrame;split;[cbn beta iota;clear -Rise Room;lia|]];exact(YaHK final t out _ fp sp fs top ExtensionFrame G Mem Ext).
Qed.
Definition paid_step_result {F} (t:state 64 F)out next fp sp top fs(hp:word 64) := (out=YaHT/\ YaH t next fp sp/\ YbD next fp sp/\ witness_chain(memory t) (w2n sp)scratchEnd top fs/\ branch_owners(memory t)top fs(w2n next)) \/YaHN t out next fp sp top fs \/exists f,w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next/\ YaHI t out next fp sp fs top f.
Theorem paid_step_state {F} (s t:state 64 F)hp fp sp top fs p n out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
intros M Ptr O Chain Owners P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG0 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:QtU.framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHR _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
assert(Ch:witness_chain(memory body_entry) (w2n sp)scratchEnd top fs).
{ eapply(YGZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];apply High,B|exact Chain]. }
assert(Own:branch_owners(memory body_entry)top fs(w2n hp)).
{ apply(YaHB _ _(w2n sp)scratchEnd top fs(w2n hp)_ Chain Owners);[vm_compute;discriminate|lia|intros a[B _];apply High,B]. }
destruct(YaHU _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- exists hp;split;[lia|left;auto 8].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(paid_list_node body_entry v hp fp sp top fs p n out Mz Pz Oz Ch Own(proj1 Src) (proj2 Src)List)as(next&Rise&Result).
exists next;split;[exact Rise|right];exact Result.
Qed.
Corollary paid_step_call {F} args pc ls rt(s t:state 64 F)hp fp sp top fs out:lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaH s hp fp sp ->YbD hp fp sp ->witness_chain(memory s) (w2n sp)scratchEnd top fs ->branch_owners(memory s)top fs(w2n hp) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->exists next,w2n hp<=w2n next/\ paid_step_result t out next fp sp top fs hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O Ch Own E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(paid_step_state _ _ hp fp sp top fs p n out)in E;[exact E|exact M|exact P|exact O|exact Ch|exact Own| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdXt.
Module QdXu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa18 Qa0Y QgX Q7F QaC Qa17 Qa7 Qa1C QdXt QdXs.
Definition due(mode:N):N:=if mode=? 1 then 306 else 130.
Definition charge {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 306 else if mode=? 0 then if bool_decide(Ya t YeL(n2w 2))then 1 else 130 else 130.
Lemma charge_zero {F}(t:state 64 F):charge 0 t<=130.
Proof. unfold charge;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 306 else if mode=? 2 then 436 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>437*(15-i)+130 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=16*bytes+stack_due fs+pending mode+130.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbD next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+306<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 436;change(pending 1)with 306;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB root ->Ya s YeL(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YhK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbD hp' fp sp' /\ Ya t YbB root' /\ Ya t YeL(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaH8 t mode hp') /\ tally(residual hp')fs' mode+306<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHZ entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcX s(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 306;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHF entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdXu.
Module QdXv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Qa7.
  Definition due {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 545 else if mode=? 0 then if bool_decide(Ya t YeL(n2w 2))then 1 else 171 else 171.
Lemma YlAd {F}(t:state 64 F):due 0 t<=171.
Proof. unfold due;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 545 else if mode=? 2 then 716 else 0.
Definition balance(bytes:N)fs mode:=134*bytes+239*chain_work fs+pending mode+171.
End QdXv.
Module QdXw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa0z QbC Qa1H Qa1D QgX Q7F Qa18 Qf0 Qa1I QdXv QdXs QdXu.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=16*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yro s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Yro s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+QdXu.charge 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFq s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHo s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 436.
assert(Z:QdXu.charge 0 t=1)by(unfold QdXu.charge;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(QdXu.charge_zero t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHk in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+QdXu.charge mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold Yph in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(QdXu.charge 2 t)with 130;change(pending 2)with 436;try change(pending 1)with 306;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->).
exists(16*residual hp);split;[unfold tally;match goal with|- context[QdXu.charge 0 ?u]=>pose proof(QdXu.charge_zero u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaFy s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHe s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[QdXu.charge 0 ?u]=>pose proof(QdXu.charge_zero u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split].
Qed.
End QdXw.
Module QdXx.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN QQ Qao Qay QbM QrN Qa8.
Open Scope N_scope.
Local Opaque evaluate source_work.
  Fixpoint changed_quote key env(p:prog 64):option N:=if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YA p)) (changed_quote key env b) |Seq a b=>if framed key a then match Yda env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j)) |_,_=>None end else Yda env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YA p+N.max i j) |_,_=>None end|_=>Yda env p end.
Lemma YlAe {F} key env: @Ydq F env ->forall p n,changed_quote key env p=Some n ->forall(s t:state 64 F)k,mapped s ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key<>FLOOKUP(locals s)key ->source_work YA p s=Some k ->k<=n.
Proof.
intros Prices;fix IH 1;intros p n Q s t k M E D W.
replace(changed_quote key env p)with(if framed key p then Some 0 else match p with|Dec _ _ _ b=>option_map(N.add(YA p)) (changed_quote key env b) |Seq a b=>if framed key a then match Yda env a,changed_quote key env b with|Some i,Some j=>Some(1+(i+j))|_,_=>None end else Yda env p|If _ a b=>match changed_quote key env a,changed_quote key env b with|Some i,Some j=>Some(YA p+N.max i j)|_,_=>None end|_=>Yda env p end)in Q by(destruct p;reflexivity).
destruct(framed key p)eqn:Fr.
{ exfalso;apply D;exact(Ybg key p Fr s t None E Logic.I). }
destruct p;try exact(YdY _ Prices _ _ Q s None t k M E ltac:(discriminate)W).
- destruct(changed_quote key env p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try discriminate E.
rewrite<-YaO in W.
match type of W with context[source_work _ _ ?u] =>destruct(Yaz YA p u)as[j J];rewrite J in W;destruct(evaluate(p,u))as[r z]eqn:B;injection E as -> <-;assert(L:j<=a)by(refine(IH _ _ A u z j M B _ J);intro Same;apply D;eapply(Ya7S key m s z);[exact Same|];intros Diff;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)end.
injection W as<-;lia.
- destruct(framed key p1)eqn:Left;[|exact(YdY _ Prices _ _ Q s None t k M E ltac:(discriminate)W)].
destruct(Yda env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(evaluate(p1,s))as[[r|]u]eqn:L;[discriminate E|].
rewrite<-?YaO in W.
destruct(Yaz YA p1 s)as[i I],(Yaz YA p2 u)as[j J].
rewrite I,J in W;injection W as<-.
pose proof(YdY _ Prices _ _ A s None u i M L ltac:(discriminate)I).
rewrite<-(Ybg key p1 Left s u None L Logic.I)in D.
pose proof(IH _ _ B u t j(YI _ _ _ _ L M)E D J).
change(1+(i+j)<=1+(a+b));lia.
- destruct(changed_quote key env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s e)as[[[v]|xs|nm xs]|];try discriminate E.
destruct(negb _);rewrite<-YaO in W;match type of E with evaluate(?q,_)=_=>destruct(Yaz YA q s)as[j J];rewrite J in W;first[pose proof(IH _ _ A s t j M E D J)|pose proof(IH _ _ B s t j M E D J)]end;injection W as<-;lia.
Qed.
End QdXx.
Module QdXy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qao Qay Qa8.
Import QdXx QbM.
Definition other:=match snd YhK with If _ _ b=>b|_=>panLang.Skip end.
Definition get2:=match other with If _ a _=>a|_=>panLang.Skip end.
Definition get0:=match other with If _ _ a=>a|_=>panLang.Skip end.
Definition cheap:=changed_quote YeL(fun _=>None)get0.
Lemma YlAf:cheap=Some 88.
Proof. vm_compute;reflexivity. Qed.
Lemma YlAg {F} (s t:state 64 F)i a b j:Ya s YeL(n2w 0) -> (n2w 0:word 64)<>n2w i ->evaluate(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w i)))a b,s)=(None,t) ->source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w i)))a b)s=Some j ->exists k,evaluate(b,s)=(None,t) /\source_work YA b s=Some k/\j=4+k.
Proof.
intros M Diff E W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w i)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(n2w 0=(n2w i:word 64)))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
rewrite(Ynk _ _ _ _ G)in E.
destruct(Yaz YA b s)as[k K].
exists k;split;[exact E|split;[exact K|]].
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W;congruence.
Qed.
Lemma YlAh {F}(s t:state 64 F)j:Ya s YeL(n2w 0) ->Ya t YeL(n2w 2) ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=96.
Proof.
intros S T Map E W.
destruct(YlAg s t 1 YRu other j S ltac:(discriminate)E W)as[k[A[B ->]]].
destruct(YlAg s t 2 get2 get0 k S ltac:(discriminate)A B)as[h[L[R ->]]].
assert(P:@Ydq F(fun _=>None))by(intros f ps p sh n Eq;intros;discriminate).
assert(D:FLOOKUP(locals t)YeL<>FLOOKUP(locals s)YeL)by(rewrite S,T;discriminate).
pose proof(YlAe YeL _ P get0 88 YlAf s t h Map L D R);lia.
Qed.
End QdXy.
Module QdXz.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qbn Qds Qg3.
Import Qk7 QxB Qa0F Qo4 QnS Qbx Qa8 Qlw QrN QdIx Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=340.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=440.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=80+30*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Ye2(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Yb1 F YA(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(Ypa F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybq:=(@QbT.Ybq F).
  Lemma set_price m f n:@Ydq F(YaI m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb1 F YA p n) -> @Ydq F(YaI(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaI in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Ydq F(YaI walk_table).
Proof. apply set_price;[exact(YSt 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=573.
Example walk_step_checked:match Yda(YaI walk_table) (snd YnS)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Yb1 F YA(snd YnS)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(Yda(YaI walk_table) (snd YnS))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
Lemma handled_call_args dst tag key h f args price handler(s:state 64 F):mapped s -> (forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->Ybq(set_locals ls(dec_clock s))p price) -> @Yb1 F YA h handler ->Ybq s(panLang.Call(Some(dst,Some(tag,(key,h))))f args) (YA(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;pose proof(paid vs body ls ret eq_refl L res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local key v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>destruct(Yaz YA h entry)as[z H];rewrite H in W;pose proof(catch entry _ _ _ mid E good H)end. injection W as<-;lia.
Qed.
Lemma bound_call_args key sh f args tail a b(s:state 64 F):mapped s -> (forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->Ybq(set_locals ls(dec_clock s))p a) -> (forall v(u:state 64 F),mapped u ->Ybq(set_var key v(set_locals(locals s)u))tail b) ->Ybq s(DecCall key sh f args tail) (YA(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;pose proof(call vs body ls ret eq_refl L res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(Yaz YA tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont _ u mid o final z T good H)end.
injection W as<-;lia.
Qed.
Lemma validate_lookup:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma walker_lookup:FLOOKUP Yi(strlit "_rlp_validate_items_body")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_body f(vs:list(panSem.v 64))p ls ret ps q sh:lookup_code Yi f vs=Some(p,(ls,ret)) ->FLOOKUP Yi f=Some(ps,(q,sh)) ->p=q/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof. intros L D;unfold lookup_code in L;rewrite D in L;match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _;split;reflexivity|discriminate L]end. Qed.
Definition validate_steps size:N:=674+1154*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybq s(Yh guestFn_rlp_validate_items) (validate_steps(YiW(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YiW(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybq _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybq s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YA(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YA c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YdY(YaI Y39)Y8B(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGO p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work walk_step _ p len walk_step_price);[exact Mu|reflexivity|reflexivity].
*apply(YdY(YaI Y39)Y8B(YaKf(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YdY(YaI Y39)Y8B _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YA in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhsp.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ I)].
Qed.
  Definition total_base:N:=470.
Definition total_rate:N:=1154.
Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YiW(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YoB p ->1<=w2n t ->w2n t<=w2n len ->k<=total_base+total_rate*YiW(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Lemma total_lookup:FLOOKUP Yi(strlit "rlp_item_total")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
Lemma el_values(a b c:panSem.v 64):EL 0[a;b;c]=a/\EL 1[a;b;c]=b/\EL 2[a;b;c]=c.
Proof. repeat split. Qed.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_span(p len h b:word 64):YAo len h b ->w2n(h+b)%w=w2n h+w2n b/\1<=w2n h+w2n b/\w2n h+w2n b<=w2n len/\ YiW(w2n(p+h)%w)0(w2n b)<=YiW(w2n p)0(w2n h+w2n b) /\YiW(w2n p)0(w2n h+w2n b)<=YiW(w2n p)0(w2n len).
Proof.
intros[A B];pose proof(Yi8 len);pose proof(Yi8 p);split;[apply sum_value;lia|split;[lia|split;[exact B|split]]].
- eapply N.le_trans;[apply Y6E;unfold wrap in*;lia|apply YUZ;lia].
- apply YUZ;lia.
Qed.
Lemma YlAi(p len h b:word 64):YAo len h b ->YoB p ->0<w2n h ->YiW(w2n(p+h)%w)0(w2n b)+1<=YiW(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Pos;pose proof(Yi8 len);pose proof(Yi8 p).
pose proof(Y6E p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkNr(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(YUZ(w2n p) (w2n h) (w2n h+w2n b)1(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YAo _ ?h ?b,In:YoB _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlAi p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YAo _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=1644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YiW(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=YiW(w2n p)0(w2n len) ->k<=count_steps(YiW(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=YiW(w2n p)0(w2n o) /\a<=20+count_rate*YiW(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YoB(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YiW(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ YiW(w2n p)0(w2n o)+1<=YiW(w2n p)0(w2n o+w2n t) /\ YiW(w2n p)0(w2n o)+YiW(w2n(p+o)%w)0(w2n t)<=YiW(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Yi8 len);pose proof(Yi8 p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNs p o B);pose proof(Y6E p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNr(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhwD c(n2w 1))as S1;rewrite Y1J in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye2(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YUZ(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YoB _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YUZ(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Y6E p o(w2n(len-o)%w))as R;pose proof(Yi8 p);pose proof(Yi8 len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNr(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdXz.
Module QdY0.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3.
Import Qk7 QxB QrN Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->YoB p ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->(k<=100 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=30+20*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Ye2(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;[lia|assumption]].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->(k<=100 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|first[left;reflexivity|right;numbers;lia]|].
all:first[left;lia|right;split;[numbers;lia|rewrite ?(proj1 WORD_ADD_0)in*;assumption]].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
End Reads.
End QdY0.
Module QdY1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa0N.
Import panSem panProps.
Import Qqb QT QN.
Import QaC QQ Qa0N Qbn Qao Qay QbM Qa8.
Import QtK Qa0P Qa0Q.
Import list.
Import Qds Qg3 QrN Q8A.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import extra.
Import QdY0 Qbx Qk7.
Lemma completed_read {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YA(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YA body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YA q(set_var name val(set_locals(locals s)mid))=Some j/\ t=YcX s final name/\ k=YA(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as -> <-.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(Yaz YA q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma header_meter {F} (s u:state 64 F) (p len:word 64)pc ls sh h b f k:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(YQG h b f)),u) ->source_work YA pc(set_locals ls(dec_clock s))=Some k ->YoB p/\ (k<=100 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)).
Proof.
intros M L E W;unfold lookup_code in L;rewrite QdY0.header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
assert(Keep:forall(x y z:word 64)j, (j<=100 \/ (2<=w2n x/\ YoB(p+n2w 1)%w)) ->YQG x y z=YQG h b f ->j<=100 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)).
{ intros x y z j D Eq;injection Eq as ->_ _;exact D. }
destruct(QdY0.header_ok F _ _ _ QdY0.header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun v _ j=>YoB p/\ (v=YQG h b f ->j<=100 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)))M(YB4 F _)eq_refl eq_refl(conj(fun _ _=>I) (fun x y z _ _ _ B _ _ D=>conj B(Keep x y z _ D)))_ _ k E ltac:(discriminate)W)as(w&_&B&D);exact(conj B(D eq_refl)).
Qed.
Definition suffix:=Dec(strlit "payload")One Ya8q(Dec(strlit "after")One Ya8r Ya8a).
Lemma suffix_price F:@Yb1 F YA suffix 145.
Proof.
assert(Q:exists n,Yda(YaI(affine_prices 0))suffix=Some n/\ n<=145)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros s r t k M E G W;exact(N.le_trans _ _ _(YdY _(YSt 0)_ _ Q s r t k M E G W)A).
Qed.
End QdY1.
Module QdY2.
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
Import QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
Import Qk7 Qa0F QrN Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz.
Section Early.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition YlAj:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=> ~YoB p/\ (forall k,k<=25 ->kx k) |_=>False end.
Theorem early_ok:spec_ok(strlit "rlp_item_header")YlAj.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _(header_table_ok F)header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Bad&Hx).
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;repeat first[contradiction|exact I|progress intros|progress values|shifts|unknown|open_step|progress unfold fails|match goal with|- _/\ _=>split end];unfold after in*;try solve[apply Hx;lia|contradiction].
all:try(intros;apply Hx;lia).
all:tests;numbers;try solve[contradiction|apply Hx;lia|lia].
Qed.
End Early.
Import QaO Qa0R Qa0Q.
Lemma no_byte {F}(s t:state 64 F)pos finish k r:mapped s ->Ya s(strlit "pos")pos ->Ya s(strlit "end")finish ->pos<>finish -> ~YoB pos ->evaluate(snd YnS,s)=(r,t) ->r<>Some TimeOut ->source_work YA(snd YnS)s=Some k ->k<=43.
Proof.
intros M P E Ne Bad Run OK W.
set(l:=[(strlit "pos",ValWord pos);(strlit "end",ValWord finish)]).
assert(I:env_is s l).
{ intros x v u;unfold l;cbn[assoc];unfold Ya in P,E.
destruct(Yc8 x(strlit "pos"))as[->|D];[congruence|].
destruct(Yc8 x(strlit "end"))as[->|D'];congruence. }
set(T:=[(strlit "rlp_item_header",YlAj)]).
assert(Valid:@specs_ok F T)by(apply specs_cons;[exact(early_ok F)|apply specs_nil]).
set(B:=fun j:N=>j<=43).
assert(G:forall w,goes T 10(snd YnS)l w 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)).
{ intro w;unfold T,l,B;rewrite Ya8v,Ya8s;unfold local_word.
open_step.
walk.
all:unfold YlAj,after in*;tests;try assumption;try lia.
- contradiction.
- split;[exact Bad|intros;lia]. }
pose proof(@goes_sound F T 10 Valid _ s l _ 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)M I(YB4 F _) (G _)r t k Run OK W)as Cost.
destruct r as[[]|];cbn[outcome]in Cost;try contradiction;try exact Cost;first[destruct Cost as(? &_&Z);exact Z|destruct Cost as(? & ? &_&_&Z);exact Z].
Qed.
End QdY2.
Module QdY3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QxB Qa0N Qa0K QU QA8 Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qqb QU QT QN.
Import QaO QaC QA8 QQ Qa0O Qa0N QxB Qa0F Qdb Qaj Qbn Qao Qay QbM Qa8 Qa0K.
Import QtK Qa0H Qa0P Qa0Q Qa0R QeL Qlw QbT.
Import list.
Import Qds QrN Q8A.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdY1.
  Definition walk_rank base limit pos(ends:list(word 64)):=87+350*YiW(w2n base) (YkF base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Yq2 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YoB pos ->YkF base pos<x ->x<=limit ->1+YiW(w2n base)x limit<=YiW(w2n base) (YkF base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNs base(pos-base)%w B)as S0;fold(YkF base pos)in S0.
pose proof(YkNr(w2n base) (YkF base pos) (YkF base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n base)x limit(YkF base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya75,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya77 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Yq2;subst t.
assert(Hfloor:Ya78 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->evaluate(Y9G,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3u _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Yq2;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Yq2 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YQG h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YAo(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8a,s)=(None,t) ->exists pos' finish' top' floor' ends',Yq2 t base limit pos' finish' top' floor' ends' /\ YkF base pos+w2n h<=YkF base pos' /\ YkF base pos<YkF base pos' /\ YkF base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5e _ _ _ _ _ _ _ stack)as U.
destruct(Ya5g _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5d _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8a)in E;cbn[Ya8a evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y4T,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMR _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YAo in fit;repeat split;lia].
unfold Yq2,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y4T,s)=(None,t))in E.
destruct(Ya8Z s t base limit pos finish top floor ends _ _ M ltac:(unfold Yq2;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YAo in fit;destruct tagged as[T|T];[contradiction|];repeat split;lia.
Qed.
Lemma read_two base pos limit x:YoB pos ->YoB(pos+n2w 1)%w ->YkF base pos+2<=x ->x<=limit ->x<wrap ->2+YiW(w2n base)x limit<=YiW(w2n base) (YkF base pos)limit.
Proof.
intros P Q L U R.
assert(E:YkF base(pos+n2w 1)%w=YkF base pos+1).
{ unfold YkF in*;replace(pos+n2w 1-base)%w with((pos-base)+n2w 1)%w by stack_removeProof.wring.
apply YMP;lia. }
pose proof(read_moves base pos limit(YkF base(pos+n2w 1)%w)P ltac:(lia)ltac:(lia)).
pose proof(read_moves base(pos+n2w 1)%w limit x Q ltac:(lia)U);lia.
Qed.
Theorem consume_walks {F} (s t:state 64 F)k base limit pos finish top floor ends:mapped s ->Yq2 s base limit pos finish top floor ends ->evaluate(Ya8p,s)=(None,t) ->source_work YA Ya8p s=Some k ->k<=429 ->exists n,n+k+8<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E K Max;rewrite Ya8s in E,K.
destruct(completed_read _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&ret&z&u&i&j&Args&Look&B&W&U&T& -> &Eq).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8P _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
destruct(header_meter s z pos(finish-pos)%w _ _ _ _ _ _ _ M Look B W)as(Read&Guard).
assert(Tail:j<=145)by(exact(suffix_price F(set_var(strlit "h") (YQG h len flag) (set_locals(locals s)z))_ _ _(YI _ _ _ _ B(M:mapped(set_locals ls(dec_clock s))))U ltac:(discriminate)T)).
change(k=5+i+j)in Eq.
pose proof(Ya8o _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YQG h len flag) (set_locals(locals s)z))in*.
destruct(Yd3 _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8q local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(Yd3 _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8r local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Yq2 s3 base limit pos finish top floor ends).
{ unfold Yq2,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya78 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Header&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split.
{ unfold walk_rank;destruct Guard as[Short|(Long&Second)].
- pose proof(read_moves base pos limit _ Read Moves Room);lia.
- pose proof(read_two base pos limit(YkF base pos')Read Second ltac:(lia)Room(Yi8(pos'-base)%w));lia. }
right.
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7E;[repeat split;discriminate|]);exact post.
Qed.
Import QaP.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdY2.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Yq2 s base limit pos pos top floor ends ->evaluate(snd YnS,s)=(r,t) ->r<>Some TimeOut ->source_work YA(snd YnS)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8v,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8v,YaO in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Y9G,s)=(r,t))in Run.
change(Yix 4(work_layer YA(source_work YA)Y9G s)=Some k)in W.
rewrite<-YaO in W.
destruct(Yaz YA Y9G s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Yda((fun _=>None))Y9G=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YdY(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb1 F YA(snd YnS)433 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YnS) (snd YnS),s)=(r,t) ->r<>Some TimeOut ->source_work YA(While(fst YnS) (snd YnS))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YA(fst YnS) (snd YnS) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YA(While(fst YnS) (snd YnS)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya8y in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YoB pos))as[In|Bad].
+assert(L:YkF base pos<YkF base finish).
{ assert(N:YkF base pos<>YkF base finish).
{ unfold YkF;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5e _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8u(snd YnS)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Yq2(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8v,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*rewrite Ya8v,YaO in H;cbn[work_layer eval local_word]in H.
rewrite P,End in H;cbn[ValWord word_cmp]in H;rewrite Z in H.
change(Yix 4(work_layer YA(source_work YA)Ya8p cur)=Some h)in H.
rewrite<-YaO in H.
destruct(Yaz YA Ya8p cur)as[j J].
rewrite J in H;change(Some(4+j)=Some h)in H;assert(Pay:h=4+j)by congruence.
destruct(consume_walks cur u j base limit pos finish top floor ends Mc Rd B J ltac:(lia))as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(87+350*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb1 F YA(snd YnS)433 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybq s(Yh guestFn__rlp_validate_items_body) (walk_cost 433(YiW(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9P in E,W.
unfold walk_cost;set(size:=YiW(w2n p0)0(w2n len0)).
replace(17+(87+350*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(87+350*size))))))by(change(2+(2+(4+(2+(7+(87+350*size)))))=17+(87+350*size));lia).
eapply Ypt;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Ypt _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YB5 _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YkF base(base+len)%w).
assert(off:YkF base base=0)by(unfold YkF;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Yq2,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaO in Work;cbn[work_layer]in Work.
set(loop:=While(fst YnS) (snd YnS))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=87+350*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,YkF;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaO in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(87+350*size)) ||change(1+(q+2)<=7+(87+350*size));nia.
Qed.
End QdY3.
Module QdY4.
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
Import QbT QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3.
Import Qk7 QxB Qa0F Qbx Qa8 QrN Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=30+20*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Ye2(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Yb1 F YA(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(Ypa F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybq:=(@QbT.Ybq F).
  Lemma set_price m f n:@Ydq F(YaI m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Yb1 F YA p n) -> @Ydq F(YaI(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaI in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Ydq F(YaI walk_table).
Proof. apply set_price;[exact(YSt 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=433.
Example walk_step_checked:match Yda(YaI walk_table) (snd YnS)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Yb1 F YA(snd YnS)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(Yda(YaI walk_table) (snd YnS))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Lists.
End QdY4.
Module QdY5.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
Import Qk7 QxB Qo4 QnS Qbx Qa8 Qlw QrN QdIx Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz QdY3 QdY4.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybq:=(@QbT.Ybq F).
Definition validate_steps size:N:=184+350*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybq s(Yh guestFn_rlp_validate_items) (validate_steps(YiW(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YiW(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybq _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybq s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YA(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YA c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YdY(YaI Y39)Y8B(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGO p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YdY(YaI Y39)Y8B(YaKf(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YdY(YaI Y39)Y8B _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YA in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhsp.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=350.
Definition total_table:specs:=[(strlit "rlp_item_header",QdY0.header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(QdY0.header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YiW(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YoB p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*YiW(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_two(p len h b:word 64):YAo len h b ->YoB p ->YoB(p+n2w 1)%w ->2<=w2n h ->YiW(w2n(p+h)%w)0(w2n b)+2<=YiW(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Next Pos;pose proof(Yi8 len);pose proof(Yi8 p).
pose proof(Y6E p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkNs p(n2w 1)Next)as Second;change(w2n(n2w 1:word 64))with 1 in Second;change(1+1)with 2 in Second.
pose proof(YkNr(w2n p)1 2(w2n h+w2n b)ltac:(lia)ltac:(lia)).
pose proof(YkNr(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(YUZ(w2n p) (w2n h) (w2n h+w2n b)2(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see;unfold QdY0.header_spec;see.
all:unfold after,QdY0.header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YAo _ ?h ?b,In:YoB _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlAi p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YAo _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YoB _,Fit:YAo _ ?h ?b|- _=>pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(YUZ(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:match goal with D:_<=100 \/ (2<=w2n ?h/\ YoB _),Fit:YAo _ _ ?b,In:YoB ?addr|- _=>destruct D as[D|[Long Next]];[|pose proof(item_two addr len h b Fit In Next Long)]end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=370.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YiW(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=YiW(w2n p)0(w2n len) ->k<=count_steps(YiW(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=YiW(w2n p)0(w2n o) /\a<=20+count_rate*YiW(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YoB(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YiW(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ YiW(w2n p)0(w2n o)+1<=YiW(w2n p)0(w2n o+w2n t) /\ YiW(w2n p)0(w2n o)+YiW(w2n(p+o)%w)0(w2n t)<=YiW(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Yi8 len);pose proof(Yi8 p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNs p o B);pose proof(Y6E p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNr(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhwD c(n2w 1))as S1;rewrite Y1J in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye2(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YUZ(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YoB _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YUZ(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Y6E p o(w2n(len-o)%w))as R;pose proof(Yi8 p);pose proof(Yi8 len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNr(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdY5.
Module QdY6.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx Qa8 QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb1 F YA(Yh guestFn_rlp_list_count) (count_steps YgD).
Proof.
refine(Ypa F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YgD in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydq F(YaI decode_table).
Proof.
apply set_price;[exact(YSt 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Yda(YaI decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb1 F YA(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Yda _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YgD,item_cost,decode_cost).
End QdY6.
Module QdY7.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=300.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps YgD+400*YgD.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps YgD+400*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdY7.
Module QdY8.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdY7 Qad QcJj.
Lemma slice_cap(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=YgD ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YhwE _ D)as[L U];unfold YgD in N.
unfold YNL,Yct in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Yhxk);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Yhxl F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Definition slices_cost:N:=1000+count_steps YgD+400*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps YgD+400*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Yhxk in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End QdY8.
Module QdY9.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbx Qa5X Qsy Qa3I Qa5Y Qa5W Qa8 Qar QT QN QQ Qao Qf0 Q7F Qbn QJ Q7t.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpk QdXz QdY5 QdY4 Q8A QrN.
Definition quick_read:=Q7t.capped_prices|+ (strlit "rlp_item",QdY7.item_cost) |+ (strlit "rlp_list_count",count_steps YgD) |+ (strlit "rlp_list_to_slices",QdY8.slices_cost) |+ (strlit "rlp_decode_fully",QdY6.decode_cost).
Definition capped_prices:=List.fold_left YkO1 YkO2 quick_read.
Lemma capped_prices_sound F:@Ydq F(YaI capped_prices).
Proof.
unfold capped_prices;apply YkO4;unfold quick_read.
refine(YlX _ _ _ _ _ _ _ _(QdY6.decode_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdY8.slices_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdY6.count_price F)).
refine(YlX _ _ _ _ _ _(Q7t.capped_prices_sound F)_(QdY7.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Yda(YaI capped_prices) (snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Yda(YaI capped_prices) (snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat5(YaI capped_prices) (Y31(YYJ decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat5(YaI capped_prices) (Y31(YYJ decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaI YYJ Y31 decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YafX F(strlit "_decode_witness_node") (Y31(YYJ decoder_row))).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F(YYJ decoder_row) (fun s hp fp sp=>Yasx decoder_row s hp fp sp Row)). }
exact(Yaff _ _ _(capped_prices_sound F) (Yafn _ _ _(capped_prices_sound F)Node)YafW _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdY9.
Module QdYA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa18 Qa0Y QgX Q7F QaC Qa7 Qa1C QdKe.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbD next fp sp ->w2n hp+8*(Ya9u f+2)<=w2n next ->Yph(residual next) (f::fs)2<Yph(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold Yph,residual;cbn[chain_work];lia.
Qed.
Theorem YlAk {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB root ->Ya s YeL(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YhK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbD hp' fp sp' /\ Ya t YbB root' /\ Ya t YeL(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ (mode=2 \/mode=0) /\ Yph(residual hp')fs' mode<Yph(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHZ entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcX s(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;reflexivity.
- unfold Yph,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHF entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;reflexivity|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdYA.
Module QdYB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qbx Qcg.
Import Q7t QdY9 QbM.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeL with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeL)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd YhK with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=Eval vm_compute in match Yda(YaI capped_prices)other with Some k=>k|None=>0 end.
Print other_price.
Lemma other_quote:Yda(YaI capped_prices)other=Some other_price.
Proof. vm_compute;reflexivity. Qed.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdYB.
Module QdYC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa18 Qa0Y QgX Q7F QaC Qa17 Qa7 Qa1C QdXt QdXs.
Definition due(mode:N):N:=if mode=? 1 then 545 else 171.
Definition pending(mode:N):N:=if mode=? 1 then 545 else if mode=? 2 then 716 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>717*(15-i)+171 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=26*bytes+stack_due fs+pending mode+171.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbD next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+545<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 716;change(pending 1)with 545;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB root ->Ya s YeL(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YhK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbD hp' fp sp' /\ Ya t YbB root' /\ Ya t YeL(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaH8 t mode hp') /\ tally(residual hp')fs' mode+545<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHZ entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcX s(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 545;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHF entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdYC.
Module QdYD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa0z QbC Qa1H Qa1D QgX Q7F Qa18 Qf0 Qa1I QdXv QdXs QdYC.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=26*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yro s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Yro s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+QdXv.due 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFq s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHo s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 716.
assert(Z:QdXv.due 0 t=1)by(unfold QdXv.due;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(QdXv.YlAd t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHk in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+QdXv.due mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold Yph in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(QdXv.due 2 t)with 171;change(pending 2)with 716;try change(pending 1)with 545;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->).
exists(26*residual hp);split;[unfold tally;match goal with|- context[QdXv.due 0 ?u]=>pose proof(QdXv.YlAd u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaFy s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHe s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[QdXv.due 0 ?u]=>pose proof(QdXv.YlAd u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split].
Qed.
End QdYD.
Module QdYE.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 Qk7 QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdY7.
Definition string_item:spec:=fun _ _ kx kr=> (forall k,k<=item_cost ->kx k) /\ (forall v w' k,k<=1000 ->kr v w' k) /\ (forall p n t w' k,k<=item_cost ->kr(panSem.RStruct[ValWord(n2w 1);p;n;t])w' k).
Lemma item_decl:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem string_ok F:@spec_ok F(strlit "rlp_item")string_item.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl).
intros vs w kx kr L(Fail&Short&Long).
destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end.
all:try solve[first[apply Fail|apply Long|apply Short];unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
End QdYE.
Module QdYF.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdY7 QdYE QdTu QdY9.
Definition pair_piece:prog 64:=match Yh guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ q _)_))))))=>q|_=>Skip end.
Definition fee f:=match YaI capped_prices(strlit f)with Some n=>n|None=>0 end.
Definition nib:=Eval vm_compute in fee "compact_to_nibbles".
Definition leaf:=Eval vm_compute in fee "node_new_leaf".
Definition scratch:=Eval vm_compute in fee "scratch_alloc".
Print nib. Print leaf. Print scratch.
Definition charges:specs:=[(strlit "rlp_item",string_item);(strlit "mpt_fail",fails 10); (strlit "compact_to_nibbles",Ye4 nib);(strlit "node_new_leaf",Ye4 leaf);(strlit "scratch_alloc",Ye4 scratch)].
Theorem charges_ok F:@specs_ok F charges.
Proof.
apply specs_cons;[exact(string_ok F)|apply specs_cons;[exact(mpt_fail_ok F)|]].
assert(Dcompact_to_nibbles:exists ps sh,FLOOKUP Yi(strlit "compact_to_nibbles")=Some(ps,(Yh guestFn_compact_to_nibbles,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dcompact_to_nibbles as(pscompact_to_nibbles&shcompact_to_nibbles&Dcompact_to_nibbles).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dcompact_to_nibbles(capped_prices_sound F _ _ _ _ _ Dcompact_to_nibbles _));vm_compute;reflexivity|].
assert(Dnode_new_leaf:exists ps sh,FLOOKUP Yi(strlit "node_new_leaf")=Some(ps,(Yh guestFn_node_new_leaf,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dnode_new_leaf as(psnode_new_leaf&shnode_new_leaf&Dnode_new_leaf).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dnode_new_leaf(capped_prices_sound F _ _ _ _ _ Dnode_new_leaf _));vm_compute;reflexivity|].
assert(Dscratch_alloc:exists ps sh,FLOOKUP Yi(strlit "scratch_alloc")=Some(ps,(Yh guestFn_scratch_alloc,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dscratch_alloc as(psscratch_alloc&shscratch_alloc&Dscratch_alloc).
apply specs_cons;[refine(Yt8 F _ _ _ _ _ Dscratch_alloc(capped_prices_sound F _ _ _ _ _ Dscratch_alloc _));vm_compute;reflexivity|].
apply specs_nil.
Qed.
Definition pair_fee:=item_cost+nib+leaf+scratch+10000.
Ltac field_case:=match goal with|-context[EL ?i ?xs]=>is_var xs;destruct(EL i xs)as[[?]|?|? ?]end.
Theorem pair_budget F:@Yb1 F YA pair_piece pair_fee.
Proof.
refine(Ypa F charges 40 _[]_(charges_ok F)_).
intros vs w L;destruct vs;[|discriminate].
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Ye4,priced|field_case].
all:unfold after,pair_fee in*;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;lia|intro Bad;vm_compute in Bad;discriminate].
Qed.
End QdYF.
Module QdYG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QbA QT QN QQ.
Open Scope N_scope.
Import Qa8 QkT.
Definition clean(r:option(panSem.result 64)):=match r with None|Some(panSem.Return _)=>True|_=>False end.
Definition YlAl {F} p n:=forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->clean r ->source_work YA p s=Some k ->k<=n.
Section Paths.
Context {F:Type}.
Variable marks:prog 64->option N.
Definition loop(_:exp 64)(_:prog 64):option N:=None.
Definition YlAm(xs:list(prog 64*N)):=forall p n,In(p,n)xs -> @YlAl F p n.
Lemma separate a b:YlAm(a++b)->YlAm a/\ YlAm b.
Proof. unfold YlAm;intro H;split;intros;apply H;apply in_or_app;auto. Qed.
Variable callee:mlstring->option N.
Lemma YlAn p:region_quote marks loop callee p=match marks p with Some n=>Some n|None=>Yix(YA p) (match p with|Dec _ _ _ b=>region_quote marks loop callee b|Seq a b=>Yn4(region_quote marks loop callee a) (region_quote marks loop callee b) |If _ a b=>YyZ N.max(region_quote marks loop callee a) (region_quote marks loop callee b) |DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>Yn4(callee f) (region_quote marks loop callee b) |panLang.Call _ f _=>callee f|While g b=>loop g b|_=>Some 0 end)end.
Proof. destruct p;reflexivity. Qed.
Lemma YlAo p:marked_regions marks p=match marks p with Some n=>[(p,n)]|None=>match p with|Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>marked_regions marks b|_=>[]end end.
Proof. destruct p;reflexivity. Qed.
Local Opaque Yi evaluate source_work.
Lemma YlAp: @Ydq F callee ->forall p n,YlAm(marked_regions marks p) ->region_quote marks loop callee p=Some n ->@YlAl F p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
assert(Nt:r<>Some TimeOut)by(destruct r as[[]|];simpl in good;congruence).
rewrite YlAn in Q;rewrite YlAo in checked.
destruct(marks p)as[v|]eqn:Mark.
{ injection Q as<-;exact(checked p v(or_introl eq_refl)s r t k M E good W). }
pose proof W as full. rewrite YaO in W. destruct p;cbn beta iota in Q,checked;cbn[work_layer]in W;try solve[rewrite Q in W;injection W as<-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(region_quote marks loop callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as<-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;lia].
rewrite<-YaO in W. match type of W with context[source_work _ _ ?entry] =>destruct(Yaz YA p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as<-;lia.
- destruct(separate _ _ checked)as[left right]. destruct(region_quote marks loop callee p1)as[a|]eqn:A,(region_quote marks loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as<-;change(1+j<=1+(a+b));lia.
+destruct(Yaz YA p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L I J).
pose proof(IH _ _ right B u _ _ _(YI _ _ _ _ L M)E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
- destruct(separate _ _ checked)as[left right]. destruct(region_quote marks loop callee p1)as[a|]eqn:A,(region_quote marks loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-YaO in W;match type of E with evaluate(?q,_)=_=>destruct(Yaz YA q s)as[j J];rewrite J in W;first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;injection W as<-;lia.
- destruct(loop e p)as[a|]eqn:P;[|discriminate Q].
injection Q as<-;discriminate P.
- unfold YgK in W. destruct(callee m)as[a|]eqn:A;destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(region_quote marks loop callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia];destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local var v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>destruct(Yaz YA h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(region_quote marks loop callee p)as[b|]eqn:B;try discriminate Q.
injection Q as<-. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ p ?entry] =>destruct(Yaz YA p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as<-;lia.
Qed.
End Paths.
End QdYG.
Module QdYH.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 Qk7 Qbx QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdY7 QdYE QdY9 QdYF QdYG QkT.
  Definition light_fee:=nib+leaf+scratch+10000.
Lemma pair_returns w:goes charges 40 pair_piece[]w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ k=>k<=light_fee) (fun _ _ k=>k<=light_fee).
Proof.
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Ye4,priced|field_case].
all:unfold after,light_fee in*;try exact I;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;exact I|intro Bad;vm_compute in Bad;discriminate].
Qed.
Lemma pair_light F:@YlAl F pair_piece light_fee.
Proof.
intros s r t k M E G W.
assert(Nt:r<>Some TimeOut)by(intros ->;exact G).
pose proof(goes_sound charges 40(charges_ok F)pair_piece s[]_ 0 _ _ _ _ M(Yhsa s) (YB4 F s) (pair_returns _)r t k E Nt W)as Out.
rewrite N.add_0_l in Out.
destruct r as[[]|];try contradiction;cbn[outcome]in Out;first[destruct Out as(? &_&H);exact H|destruct Out as(? & ? &_&_&H);exact H].
Qed.
Definition tag_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some light_fee else None|_=>None end.
Definition clean_fee:N:=Eval vm_compute in match region_quote tag_pair loop(YaI QdY9.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print clean_fee.
Theorem clean_step F:@YlAl F(Yh guestFn__decode_step)clean_fee.
Proof.
apply(YlAp tag_pair _(QdY9.capped_prices_sound F)).
- assert(E:marked_regions tag_pair(Yh guestFn__decode_step)=[(pair_piece,light_fee)])by(vm_compute;reflexivity).
rewrite E;intros q n[Eq|[]];injection Eq as<- <-;apply pair_light.
- vm_compute;reflexivity.
Qed.
End QdYH.
Module QdYI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qbx Qcg QdXy QdYB.
Import Q7t QdY9 QbM.
Import extra.
Import QdYH QdXz.
Lemma completed_binding {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YA(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YA body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YA q(set_var name val(set_locals(locals s)mid))=Some j/\ k=YA(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as ->_.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(Yaz YA q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma completed_price {F}(s t:state 64 F)j:Ya s YeL(n2w 1) ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=30500000000000.
Proof.
intros M Map E W.
rewrite(YaHY _ M)in E.
destruct(Yaz YA YRu s)as[k K].
assert(J:j=4+k).
{ change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite(branch_guard _ _ _ _ M)in W.
rewrite YaO in K;change(Yix 4(work_layer YA(source_work YA)YRu s)=Some j)in W.
rewrite K in W;injection W;auto. }
destruct(completed_binding _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&v&u&z&i&h&L&R&I&T&H&B).
rewrite(proj1 Map)in L.
destruct(table_body _ _ _ _ _[(strlit "db",One);(strlit "p",One);(strlit "n",One)] (Yh guestFn__decode_step) (Comb[One;One])L ltac:(vm_compute;reflexivity))as[->_].
pose proof(clean_step F(set_locals ls(dec_clock s))_ _ _ Map R ltac:(exact Logic.I)I)as Cost.
assert(End:@Yb1 F YA decode_tail 1000).
{ assert(Q:exists n,Yda(YaI capped_prices)decode_tail=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros a r c k' P Run G X;exact(N.le_trans _ _ _(YdY _(capped_prices_sound F)_ _ Q a r c k' P Run G X)A). }
pose proof(YI _ _ _ _ R(Map:mapped(set_locals ls(dec_clock s))))as U.
pose proof(End(set_var(strlit "d")v(set_locals(locals s)u))_ _ _ U T ltac:(discriminate)H)as Tail.
change(k=YA YRu+i+h)in B.
assert(S:YA YRu<=100)by(vm_compute;discriminate).
assert(C:clean_fee<=30400000000000)by(vm_compute;discriminate).
lia.
Qed.
End QdYI.
Module QdYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 QdKg QdKf QdKh Qcg Qcz QdXv QdXy QdYB.
Import QdXs QdXu QdXw Q7t QdY9 QdYA QbM QdYI.
Definition exit_due(mode:N):N:=if mode=? 1 then 420 else 130.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(res,t) ->res<>Some TimeOut ->source_work YA(snd YhK)s=Some j ->j<=12900000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdXs QdXu QdXw.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=41900000000000/\ 1600000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+16)/16.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k+owed C r t<=YA witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykd8 C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=100000000000*exit_due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold exit_due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Ytr z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:exit_due mode<=pending mode+130)by(unfold exit_due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(exit_due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHq _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YA witness_scan<=100000000000*QdXu.charge mode u).
{ unfold QdXu.charge;unfold exit_due in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode.
destruct Config as(Map&_&_&_&Md&_).
pose proof(completed_price(dec_clock z)u j Md Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeL(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlAh(dec_clock z)u j Md U Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YA witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+16))16 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(QdXu.charge mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdYJ.
Module QdYK.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qk7 Qbx QrN Q8A QdXz QdY5 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdY7 QdYE QdYF QkT QJ Q7t QdY9.
Definition at_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some pair_fee else None|_=>None end.
Definition no_loop(_:exp 64)(_:prog 64):option N:=None.
Definition step_fee:N:=Eval vm_compute in match region_quote at_pair no_loop(YaI QdY9.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print step_fee.
Lemma step_checked:region_quote at_pair no_loop(YaI QdY9.capped_prices) (Yh guestFn__decode_step)=Some step_fee/\ marked_regions at_pair(Yh guestFn__decode_step)=[(pair_piece,pair_fee)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem step_work F:@Yb1 F YA(Yh guestFn__decode_step)step_fee.
Proof.
destruct step_checked as(Q&Mark).
intros s r t k M.
refine(Y2d at_pair no_loop(YaI QdY9.capped_prices) (fun _(_:state 64 F)=>True) (fun _=>true)_ _ _ _ _ _ Q s r t k I M).
- intros;exact I.
- intros f ps b sh n D P u v w j _;exact(QdY9.capped_prices_sound F _ _ _ _ _ D P u v w j).
- apply YS4;intros q n In;rewrite Mark in In;destruct In as[Eq|[]];injection Eq as<- <-.
intros u v w j _;exact(pair_budget F u v w j).
- vm_compute;repeat split.
Qed.
End QdYK.
Module QdYL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 Qbx QdKg QdKf Qcg Qcz.
Import panProps.
Import QdXs QdXu QdXw QdYJ QbM.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->YdR C(set_var key v s)q n) ->YdR C s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:YdR C s p a ->YdR C s(Seq p(panLang.Return e)) (1+(a+YA(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YA(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YA(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YA(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QsE Q7t QdY9 QdYK Qpk.
Definition pair_table:=QdY9.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Ydq F(YaI pair_table).
Proof.
unfold pair_table;refine(YlX _ _ _ _ _ _(QdY9.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Yda(YaI pair_table)(snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Yda(YaI pair_table)(snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=1600000000000.
Definition body_allowance C:=YA witness_scan+28*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=41900000000000/\ 1600000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,YdR C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- YdR _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 306 in L;nia.
- exact(fun R=>proj2(YdS witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End QdYL.
Module QdYM.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcc Qar Qcg QdYL Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdYM.
Module QdYN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t QdYL.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdYM Qcl Qcn QJ QG.
Definition from_base:N:=50970446031453.
Definition decode_base:N:=50970446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",44800000000158);(strlit "_decode_witness_node_mpt",44800000000125); (core_name,44800000000104)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh funded_prices)).
Proof.
refine(Ya8 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Y53 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdYN.
Module QdYO.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qcc Qar Qcg QdYL Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdYN QyO QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->YdR C s mpt_in from_base).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:YZ u).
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
pose proof(proj1(YdS mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QdYO.
Module QdYP.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ QgM Qaf Qjb Qbn Qrh QQ Qao QoO QoR QbM Qbx Qa8 Qms Qcn Qfl QdKF Qwb QdKK QdKL Qo6 QeC Qpk.
Open Scope N_scope.
Import Qwh.
Definition YMX:=walk_table|+ (strlit "memcpy",QdVN.copy).
Lemma YlAq F:@Ydq F(YaI YMX).
Proof.
intros f ps p sh n Decl Lookup.
unfold YMX,YaI in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|Z].
- subst f;injection Lookup as<-;exact(QdVN.YZS F ps p sh Decl).
- exact(Ykal F _ _ _ _ _ Decl Lookup).
Qed.
Definition ref_price:N:=Eval vm_compute in match cell_body YMX(Yh guestFn_node_write_ref)with Some n=>n|None=>0 end.
Print ref_price.
Definition short_table:=YMX|+ (strlit "node_write_ref",ref_price).
Lemma YlAr:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(Yh guestFn_node_write_ref,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlAs:cell_body YMX(Yh guestFn_node_write_ref)=Some ref_price.
Proof. vm_compute;reflexivity. Qed.
Lemma short_table_sound F:@Ydq F(YaI short_table).
Proof.
exact(YlX _ _ _ _ _ _(YlAq F)YlAr(Ykaf F _ _ _(YlAq F)YlAs)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhW with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhW=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque short_table sharp_rows.
Theorem walk_row_work F:@Yb1 F YA YhW walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykaf F _ _ _ _ B).
exact(YlX _ _ _ _ _ _(short_table_sound F)finish_decl(Ykaf F _ _ _(short_table_sound F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbGH.
Theorem sharp_walk_work {F} root(start:state 64 F):YbGL root start ->YbZ root start(While Yig YhW)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yig YhW)st/\mapped st/\ ((~Yb0q Yig st/\j=0) \/exists ptr chain,YkH st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbGI _ _ _ Layout);nia].
eapply(Yos YA Yig YhW inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0q Yig st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGI _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1l YhW eq_refl F _ _ Body).
- assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0q Yig u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGK;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbGH))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbGH))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbGH.
Theorem fill_covered:YjL(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ykah Ykag));intros input ctxt s0 k(Env&Size).
refine(YUL _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QdYP.
Module QdYQ.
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
Import QU QT QbT Qao QQ QN QbA QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qbq Qhj Qem Qzm QkT Qlm Qm0 QbT.
Local Opaque root_lookup.
Import Qj2 Qet Qc6 Qcw QbH Qce Qav Qe3 Qfd QJ QeQ Qao Qbq Qg2 QaP Qbt QkT Qad Qax Qf6 Qlm Qm0.
Local Opaque root_lookup.
  Definition depth:N:=960000.
    Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(YoG(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybq s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=YoG gs<=n.
Lemma fits_other n gs key v:YaD1 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,YoG;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YtF(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybq s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(Yqo(fits(YoG(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YA(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaO in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YA(While g body)+(YA(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(Yaz YA body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(Yaz YA(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg8 p)(excludes_site Ynb Yno p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/YoG(globals s)=1+w2n Yy).
{ unfold YoG;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yie p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold YoG in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6x(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YtF(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6y _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=YoG(globals t)<=YoG(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yqo(fits(YoG(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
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
intros C0 L E;unfold lookup_code in L;rewrite Yey in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(Yd8 _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,YoG;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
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
destruct(Ypv _ _ _ _ Q)as(z&_&R).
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
pose proof(growing_env(YoG(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:Yhi root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>Yix(YA p)(heap_quote b) |DecCall _ _ f args b=>match bodies f with Some u=>Yix(YA p)(Yn4(Some u)(heap_quote b))|None=>if grows f then Yix(YA p)(Yn4(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>Yix 1(Yn4(heap_quote a)(heap_quote b)) |If _ a b=>Yix(YA p)(YyZ N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YA p)else None|None=>None end else match bodies f with Some u=>Some(YA p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body u.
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
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YP2 root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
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
pose proof(YkLG st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(YasS _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End QdYQ.
Module QdYR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Import panLang.
Import Qet Qa1 Qbt Qbq QQ QT QaC QJ QjB QaA.
Import Ast.
Import Q6y QqX QqD Qa7r.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT Qa1 QU QaM QJ QaC QQ Qbq.
Import Parameters SourceSemantics.
Import QjB Qad Qax ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7 QaN Qa7y Qa7x Qa82 Q6y.
Import alignment.
Import Qa87 Qa7s QqX Qt6 Qrx Qfe QaQ Qbt Qpy QZH Qa8Z Qa88 Qar Qa8a Qa83 QU.
Import SourceSemantics.
Import QyY Qa8d Qa8g Qa8w Qa8o Qrx Qt6 QqX.
Import Qa8h Qo6 Qtf.
Import Qa7s Qa8L Qa8p Qa8N Qa8y Qa91 Qaf8 Qa8Q Qa8M Qa7x QqD Qa7r Q6y Qax Qet QdYQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qg2.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbFY.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->evaluate(Y8t,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold YwJ in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbFK(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(YoG(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YI _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbFZ in Run;pose proof(alloc_takes(strlit "buf")One YbFY buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbH8 entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcX s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=YnE n f.
Proof. unfold YnE;destruct(YbHg n f)eqn:B;[lia|]. pose proof(YbHf n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->Ypk s value vlen vf ->eval s(Yi3 48)=Some(ValWord value) ->eval s(Yi3 56)=Some(ValWord vlen) -> (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YnE clen cf+YnE vlen vf ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbIU _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbIU _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(YnE clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yi3 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y3P frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(Yok(w2n pad)136) -> (YUy child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=YnE clen cf+w2n(Y0F child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(YnE clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40(n2w(YnE clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(YnE clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YvS evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YI9,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yi3 48)=eval s(Yi3 48))by(apply(YPN s entry node 48 Node Ne);reflexivity).
destruct(YbKY entry mid(YnE clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y2a entry child=Y0F child tag len)by(unfold Y2a,YbJh,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YI9=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybg key YI9 Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YvS evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YI _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJu child tag len in let sz:=YbJw width 0 16 in mapped s ->YaH s hp fp sp ->YbD hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+YnE vlen vf+9<dimword 64 ->eval s(Yi3 160)=Some(ValWord value) ->eval s(Yi3 168)=Some(ValWord vlen) ->Ypk s value vlen vf -> (forall m,holds frame m ->forall a,YbK7 node value vlen a ->m a=memory s a) ->Y3P frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJy frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(Yok(w2n pad)136) -> (forall i,i<16 ->YUy(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+YnE vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YwJ(n2w 0)).
{ unfold entry,Ya,YwJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YvS evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YvS evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YJG,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s entry node i Node Ne);reflexivity).
pose proof(YbKN entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKO entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")YJG eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybg(strlit "k")YJG eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Ypk mid value vlen vf)by(apply(Y3g s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YI _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbIZ s fr node ->evaluate(Yzx,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbHD in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKc s fr node ->evaluate(Yzx,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbIA _ _ _ _ _ _ _ _ _ _ YbHD L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKb(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKa;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKj s fr node ->evaluate(Yzx,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbIA _ _ _ _ _ _ _ _ _ _ YbHD L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKB(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbKD _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbKC _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdP2 root start ->mapped u ->reached root start YZE u ->YkH u sp(fr::rest) ->evaluate(Yzx,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]); [exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdYR.
Module QdYS.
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
Import QT QU QN Qbe QaZ Qar QQ QgX.
Import alist.
Import QaC QJ QU QaZ QgM Qaf QQ Qao Qay QoR Qu6 QbT QbM Qbq Qms Qfl QdKF QdKK Qo6 QeC.
Import panSem.
Import QN QU Qbq QQ QT QaC Qms Qqu QJ Qao Qa7f Qaf QaM.
Import Qo6 Qa8Q Qar.
Import panProps.
Import QgX Qap Qbe QaZ Qms Qdd Qa7 QgM.
Import Parameters.
Import Qu8.
Import ProtectedGlobal Qo6 Qa4.
Import Qar Qwh QdYP QdKK Qa8Q Qa8M QuD Qa8P Qa7t Qqu Qu6 Qaf8 QaJT Qlw QdYQ QdYR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition nd_e:exp 64:=match YhW with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match YhW with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:YhW=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq YrN YZE)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table YrN with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YL8 with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table YrN=Some scan_price/\cell_body walk_table YL8=Some push_price/\ arena_check grows YrN=true/\arena_check grows YL8=true/\arena_check grows YcAs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YA YZE+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows YhW=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price YhW YrN nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Ybq(set_var k v s)q n) ->Ybq s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Ypt k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->Ybq s p b ->Ybq s(If e p q)(YA(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite YaO in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?YaO in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(Yaz YA p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold Yix in K;cbn[option_map]in K;assert(Eq:k=YA(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIf root start.
Hypothesis Sites:YdP2 root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start YhW s ->mapped s ->YZ s ->YkH s sp(q::rest) ->evaluate(YhW,s)=(None,t) ->source_work YA YhW s=Some k ->exists next after,YkH t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown YhW s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(Yd3 _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(YgT _ _ _ Read)as(node& ->).
destruct(Yd3 _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(YgT _ _ _ Tag)as(kd& ->).
destruct(Yd3 _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(Yd3 _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya5 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbB q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YkH entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start YZE mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbId entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YI _ _ _ _ Scan Me)as Mm.
pose proof(grown YrN entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcX s _ _))with(room last)in Mono|-*.
destruct(YbIe entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold YZE in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb77)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-   pose proof(YbIX mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbIg;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya5 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcAs fin last None G3(YI _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-   assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,YkH last next(new::q::rest)).
{ destruct(YbGB entry mid YrN _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbU _ _(YbM _ 4)YrN(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbGO mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbIg;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:Ybq s YhW push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply Yxw;[exact(fun r1 t1 k1 E1 N1 W1=>Ykaf F _ _ _(Ykal F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(YrN,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold YZE;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>Ykaf F _ _ _(Ykal F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdYS.
Module QdYT.
Import Qo6.
Import Qgr QmN.
Import Qaf8 SiteTracker QT Qab QQ.
Import QpE Qbp QaX Qa3 QaP Qcs QN Qap QaH QJ.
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
Import QeG Qa2 QaH.
Import QT QN QQ Qar Qa3 QaN5 QJ Qgr QmN.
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
Import QT QN Qbe Qar QQ Qad.
Import alist.
Import QJ QgM Qjb QQ Qao QbA Qay QoR QbM Qms Qfl QdKF QdKK Qo6 QeC.
Import panSem.
Import Qad QN Qet QQ QT Qms QJ Qjb Qao Qa7f QaM.
Import Qo6 Qa8Q Qar Qp0.
Import panProps.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdYP QdKK Qa8Q Qp0 Qaf8 QdYS Qf0 QuO QdYQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rate:N:=10000000000000.
Local Opaque walk_table YhW.
Fixpoint straight(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Seq x y|If _ x y=>straight x&&straight y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|While _ b=>straight b|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBY r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBZ _ H _ _ _ E)|discriminate H].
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
Lemma walk_plain:straight YhW=true/\straight(While Yig YhW)=true.
Proof. Local Transparent YhW. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YhW.
  Lemma arena_gap {F} (s u:state 64 F):YZ s ->YZ u ->room u+2<=room s ->room u+8<=room s.
Proof.
intros(p&f&g&(P&_)&_&L&_&_&_&A&_) (q&h&i&(Q&_)&_&U&_&_&_&B&_).
apply aligned_iff in A;apply aligned_iff in B.
change(w2n p mod 8=0)in A;change(w2n q mod 8=0)in B.
change(w2n p<=w2n Yy)in L;change(w2n q<=w2n Yy)in U.
unfold room,lift,YoG;rewrite P,Q;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)L),(proj2(N.leb_le _ _)U).
rewrite(proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n p))), (proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n q))).
pose proof(N.div_mod(w2n p)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n q)8 ltac:(discriminate));lia.
Qed.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\True/\True.
Proof. split;[vm_compute;discriminate|split;exact Logic.I]. Qed.
Lemma loop_steps:YA(While Yig YhW)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yig.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIf root start.
Hypothesis Sites:YdP2 root start.
Hypothesis Size:YbGL root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:YkH s sp frames ->eval s Yig=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Yig.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Yig Yvt eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:YkH s sp[] ->eval s Yig=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Yig Yvt eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Yig.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s sp frames ->evaluate(While Yig YhW,s)=(None,t) ->source_work YA(While Yig YhW)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yig)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhW,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Yaz YA YhW(dec_clock s))as[j J].
rewrite<-?YaO,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YhW P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykh]in W;destruct(Yaz YA(While Yig YhW)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbHK(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHK(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Yix Yn4 YyZ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
End Loop.
End QdYT.
Module QdYU.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QN QT Qa8 Qbx Qds QeC Qv8 Qhc Qfo QmY QlU Qkw QmX QbA QEk Qg3 QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaP QeQ Qay QbM Qao QbA QT QN Qds Qg3 Qa8 Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr QJT Qt1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition field_low:YoP:=Yl4B|+ (strlit "fn_mul",Yl40).
Lemma YlAt F:@Ydq F(YaI field_low).
Proof.
refine(YsB _ _ _ _ _).
- unfold Yl4B;apply sink_sound;[exact(Yke6 F)|apply List.Forall_app;exact(conj(Yl4A F)(YSl F))].
- refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Yl41 F)].
Qed.
Definition YlAu:=sink sharp_rows 300 field_low(strlit "secp256k1_recover").
Definition YlAv:N:=Eval vm_compute in match YaI YlAu(strlit "secp256k1_recover")with Some n=>n|None=>0 end.
Lemma curve_checked:Ykdb(YaI YlAu) "secp256k1_recover" YlAv=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem YlAw F:@Yb1 F YA(Yh guestFn_secp256k1_recover)YlAv.
Proof.
refine(Ykdc YlAu "secp256k1_recover" _ _ _ ltac:(vm_compute;reflexivity)curve_checked).
unfold YlAu;apply sink_sound;[exact(YlAt F)|exact(YSl F)].
Qed.
Print YlAv.
Definition YlAx:N:=sharp_steps 0.
Print YlAx. Eval vm_compute in YlAx.
Definition YlAy:N:=Eval vm_compute in YlAv+2*YlAx+30000.
Print YlAy.
Definition YlAz:specs:=[(strlit "u256_is_zero",Ye4 200);(strlit "u256_lt",Ye4 200);(strlit "u256_gt",Ye4 300); (strlit "heap_mark",Ye4 100);(strlit "alloc",Ye4 100);(strlit "heap_release",Ye4 100); (strlit "rlp_put_u256",priced(fun _=>YhxS)(fun vs v=>written 1 41(YBH vs)v)); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Ys2(w2n n)|_=>0 end)YOm); (strlit "rlp_encode_word",priced(fun _=>380)(fun vs v=>written 1 9(YBH vs)v)); (strlit "rlp_list_header_len",priced(fun _=>128)(fun _=>YFX 1 9)); (strlit "rlp_encode_list_header",priced(fun _=>390)(fun vs v=>written 1 9(YBH vs)v)); (strlit "keccak256",priced sharp_price YkQQ);(strlit "secp256k1_recover",Ye4 YlAv); (strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end)copied)].
Lemma YlB0 F:@specs_ok F YlAz.
Proof.
unfold YlAz;apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ 300 _ _ _ _);[look_up|vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply YhxL|apply specs_cons;[apply YKj|apply specs_cons;[apply YhxM|]]].
apply specs_cons;[apply YhxT|apply specs_cons;[apply Yhx8|apply specs_cons;[apply Yhx4|]]].
apply specs_cons;[apply Yhwz|apply specs_cons;[apply Yhx5|apply specs_cons;[apply keccak_spec|]]].
apply specs_cons;[eapply(Yt8 F _ _ _ _ _);[look_up|exact(YlAw F)]|].
apply specs_cons;[apply Y78|apply specs_nil].
Qed.
End QdYU.
Module QdYV.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN Q8A.
Import IRBackCapDecoderItems QMo Qab Qk7 Q7t.
Import QdTt QdTu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
  Definition YlB1(n:N):N:=match n with 0=>57|_=>Yl43 n end.
Definition YQb:N:=120.
Definition three_cells(w:world) (node node':word 64):Prop:=ordinaryDomain node/\ordinaryDomain(node+n2w 40)%w/\ordinaryDomain(node+n2w 48)%w/\ YgM w node=n2w 2/\YgM w(node+n2w 40)%w=n2w 0/\YgM w(node+n2w 48)%w=node'.
Section Walk.
Variable F:Type.
Lemma YlB2 n:n<>0 ->YlB1 n=Yl43 n.
Proof. destruct n;[intro H;contradiction H;reflexivity|reflexivity]. Qed.
Theorem YlB3:@spec_ok F(strlit "memeq") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YlB1(w2n n)|_=>0 end) (fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _(specs_nil)YhwR eq_refl).
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
destruct(N.eq_dec(w2n n)0)as[Z|Nz].
2:{ rewrite(YlB2 _ Nz)in*;apply YhwQ;intros;[apply Hx|apply Hr;[|exact I]];unfold Y0l,YhwN,YhwO,Yl43 in*;lia. }
replace n with(n2w 0:word 64)in*by(rewrite<-Z;apply n2w_w2n).
change(w2n(n2w 0:word 64))with 0 in*;change(YlB1 0)with 57 in*.
unfold guestFn_memeq;open_step;walk.
all:repeat match goal with|- goes _ _(While _ _) ?l _ ?c _ _ _ _=>apply(Ye2(fun e _ k=>e=l/\k=c));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[apply Hx;unfold after;lia|split;intro;[contradiction|walk]]]end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
all:exfalso;match goal with H:(if word_cmp Equal(n2w 0) (n2w _)then _ else _)<>_|- _=>apply H;reflexivity end.
Qed.
Lemma YlB4:YmY(fun _=>false) (Yh guestFn_memeq)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma memeq_reads s t r:code s=Yi ->evaluate(Yh guestFn_memeq,s)=(r,t) ->memory t=memory s/\globals t=@globals 64 F s.
Proof.
intros C E;split.
- exact(YCM(fun u:state 64 F=>memory u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ YlB4 s t r C E).
- exact(YCM(fun u:state 64 F=>globals u) (fun _=>false)ltac:(intros f Q;discriminate Q)_ YlB4 s t r C E).
Qed.
Definition YlB5:spec:=fun vs w kx kr=>match vs with[_;_;panSem.Val(Word n)]=>(forall k,k<=YlB1(w2n n) ->kx k) /\forall v k,k<=YlB1(w2n n) ->kr v w k|_=>False end.
Theorem quiet_ok:@spec_ok F(strlit "memeq")YlB5.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
assert(B:body=Yh guestFn_memeq)by(rewrite YhwR in D;injection D as _<- _;reflexivity).
destruct vs as[|a[|b[|[[n]|?|? ?] [|? ?]]]];try contradiction;destruct H as[Hx Hr].
pose proof(YlB3 ps body sh D s w _(fun j=>j<=YlB1(w2n n)) (fun _ _ j=>j<=YlB1(w2n n))M W L Sh(conj(fun j Q=>Q) (fun _ _ j Q _=>Q))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx _ Q).
destruct Q as(w' &_&Q);exists w;split;[|exact(Hr _ _ Q)].
subst body;destruct(memeq_reads s t _(proj1 M)E)as[E1 E2];destruct W as[W1 W2];split;[rewrite E1;exact W1|intro x;rewrite E2;apply W2].
Qed.
Definition node_table:specs:=[(strlit "memeq",YlB5);(strlit "mpt_fail",fails 10)].
Lemma node_table_ok:@specs_ok F node_table.
Proof. apply specs_cons;[exact quiet_ok|apply specs_cons;[exact(mpt_fail_ok F)|apply specs_nil]]. Qed.
Lemma YlB6 n:YlB1 n<=Yl43 n.
Proof. unfold YlB1,Yl43;destruct n;lia. Qed.
  Lemma YlB7 pos node nibs n w:w2n pos<=w2n n ->goes node_table 40 YBy(walking pos node nibs n)w 0(fun k=>k<=walk_round(w2n n)) (fun _ _ k=>k<=walk_round(w2n n)) (fun l _ k=>k<=walk_round(w2n n) /\ordinaryDomain node/\exists pos' node',l=walking pos' node' nibs n/\w2n pos'<=w2n n/\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos/\k<=YQb/\three_cells w node node')) (fun _ _ k=>k<=walk_round(w2n n)).
Proof.
intro Le;unfold YBy,walking;cbn[snd YaI9 Yh guestFn_trie_walk panLang.body];open_step;unfold node_table,YlB5;look.
all:unfold after,walk_round in*;tests.
all:try match goal with K:_<=YlB1(w2n ?x) |- _=>assert(w2n x<=w2n n)by(first[match goal with Q:x=(_-_)%w|- _=>rewrite Q,sub_value by exact Le;lia end|match goal with Q:w2n x<=w2n(_-_)%w|- _=>rewrite sub_value in Q by exact Le;lia end]);idtac end.
all:try match goal with K:_<=YlB1 ?x|- _=>pose proof(YlB6 x);unfold Yl43 in*end.
all:try lia.
all:repeat match goal with H:context[(?a+n2w 0)%w] |- _=>rewrite(proj1 WORD_ADD_0)in H end;try assumption.
- match goal with Q:w2n ?x<=w2n(_-_)%w|- _=>rewrite sub_value in Q by exact Le end;pose proof(Yi8 n).
eexists _,_;split;[reflexivity|];rewrite sum_value by lia;split;[lia|].
destruct(N.eq_dec(w2n(YgM w(node+n2w 40)%w))0)as[Zl|Nz].
+right;assert(Zw:YgM w(node+n2w 40)%w=n2w 0)by(rewrite<-Zl;symmetry;apply n2w_w2n).
split;[rewrite Zw;apply WORD_ADD_0|split;[rewrite Zl in*;cbn[YlB1]in*;unfold YQb;lia|unfold three_cells;repeat split;assumption]].
+left;lia.
- eexists _,_;split;[reflexivity|].
assert(w2n pos<>w2n n)by(intro Q;match goal with H:pos<>n|- _=>apply H end;rewrite<-(n2w_w2n pos),Q;apply n2w_w2n).
pose proof(Yi8 n);rewrite YMP by lia;split;[lia|left;lia].
Qed.
Lemma YlB8(s t:state 64 F)w pos node nibs n r k:mapped s ->YND s w ->env_is s(walking pos node nibs n) ->w2n pos<=w2n n ->evaluate(YBy,s)=(r,t) ->r<>Some TimeOut ->source_work YA YBy s=Some k ->k<=walk_round(w2n n) /\(r=None ->ordinaryDomain node/\exists pos' node',env_is t(walking pos' node' nibs n) /\w2n pos'<=w2n n/\(k+10+1000*w2n pos<=1000*w2n pos' \/pos'=pos/\k<=YQb/\three_cells w node node')).
Proof.
intros M W0 E Le Run Nt K.
pose proof(goes_sound node_table 40 node_table_ok YBy s _ _ 0 _ _ _ _ M E W0(YlB7 pos node nibs n w Le)r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try contradiction;try(split;[exact Out|discriminate]); [destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &El&_&Q&D&p' &n' & -> &B)];try(split;[exact Q|discriminate]).
split;[exact Q|intros _;split;[exact D|exists p',n';split;[exact El|exact B]]].
Qed.
End Walk.
End QdYV.
Module QdYW.
Import Base.
Import panLang.
Import panSem.
Import Qa07 Qew Qay.
Import List.
Import ListNotations.
Open Scope N_scope.
  Section Walk.
Context {F X:Type} (charge:prog 64->N) (p:prog 64) (frame:X->state 64 F) (good marked:X->Prop) (terminal edge:N) (progress:X->N).
Local Definition YlB9 x fuel:=set_clock fuel(frame x).
Variable advance:forall x fuel r t k,good x ->evaluate(p,YlB9 x fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(YlB9 x fuel)=Some k ->k+progress x<=terminal \/exists y fuel' h,good y/\ fuel'<fuel/\ evaluate(p,YlB9 y fuel')=(r,t) /\ source_work charge p(YlB9 y fuel')=Some h/\ (k+progress x<=h+progress y \/marked x/\ k+progress x<=edge+h+progress y).
Theorem marked_walk fuel x r t k:good x ->evaluate(p,YlB9 x fuel)=(r,t) ->r<>Some TimeOut ->source_work charge p(YlB9 x fuel)=Some k ->exists path:list X,List.NoDup path/\ (forall y,List.In y path ->marked y) /\ k+progress x<=terminal+edge*N.of_nat(List.length path).
Proof.
intros small run ok work.
assert(trace:forall f x h,good x ->evaluate(p,YlB9 x f)=(r,t) ->source_work charge p(YlB9 x f)=Some h ->exists path:list X,List.NoDup path/\ (forall y,List.In y path ->marked y/\ exists n,n<=f/\ evaluate(p,YlB9 y n)=(r,t)) /\ h+progress x<=terminal+edge*N.of_nat(List.length path)).
{ clear x k small run work;induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct(advance x f r t h fits E ok W)as[stop|(y&f' &j&ys&lt&next&grade&spent)].
- exists[];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct(IH f' lt y j ys next grade)as(path&unique&seen&cost).
destruct spent as[free|[mark paid]].
+exists path;split;[exact unique|split;[|lia]].
intros a prev;destruct(seen a prev)as[m(n&nf&visit)];split;[exact m|exists n;split;[lia|exact visit]].
+exists(x::path);split.
*constructor;[|exact unique]. intro twice. destruct(seen x twice)as[_(n&nf&again)].
apply ok. eapply(Ya4U p(YlB9 x f)n r t);[cbn;lia|exact E|exact again].
*split.
-- intros a[<-|prev];[split;[exact mark|exists f;split;[lia|exact E]]|].
destruct(seen a prev)as[m(n&nf&visit)];split;[exact m|exists n;split;[lia|exact visit]].
-- cbn[List.length];rewrite Nat2N.inj_succ;nia. }
destruct(trace fuel x k small run work)as(path&unique&seen&cost).
exists path;split;[exact unique|split;[intros y Y;exact(proj1(seen y Y))|exact cost]].
Qed.
End Walk.
  Lemma YlBA {A0 B0:Type} (f1 f2 f3:A0->B0) (path:list A0) (all:list B0):List.NoDup path -> (forall x y,List.In x path ->List.In y path ->f1 x=f1 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f2 x=f2 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f3 x=f3 y ->x=y) -> (forall x y,List.In x path ->List.In y path ->f1 x<>f2 y/\ f1 x<>f3 y/\ f2 x<>f3 y) -> (forall x,List.In x path ->List.In(f1 x)all/\ List.In(f2 x)all/\ List.In(f3 x)all) ->3*N.of_nat(List.length path)<=N.of_nat(List.length all).
Proof.
intros U I1 I2 I3 D A.
assert(One:forall f:A0->B0,(forall x y,List.In x path ->List.In y path ->f x=f y ->x=y) ->List.NoDup(List.map f path)).
{ intros f I;clear -U I;induction path as[|x r IH];[constructor|cbn[List.map];inversion U as[|? ? N R];subst;constructor].
- intro Q;apply List.in_map_iff in Q as(y&E&Y);apply N;rewrite<-(I y x(or_intror Y) (or_introl eq_refl)E);exact Y.
- apply IH;[exact R|intros a b Ia Ib;apply I;right;assumption]. }
assert(Two:List.NoDup(List.app(List.map f1 path) (List.app(List.map f2 path) (List.map f3 path)))).
{ apply List.NoDup_app;[exact(One f1 I1)|apply List.NoDup_app;[exact(One f2 I2)|exact(One f3 I3)|]|].
- intros y Y Z;apply List.in_map_iff in Y as(a& <- &Ia);apply List.in_map_iff in Z as(b&E&Ib);exact(proj2(proj2(D a b Ia Ib)) (eq_sym E)).
- intros y Y Z;apply List.in_map_iff in Y as(a& <- &Ia);apply List.in_app_iff in Z as[Z|Z];apply List.in_map_iff in Z as(b&E&Ib).
+exact(proj1(D a b Ia Ib) (eq_sym E)).
+exact(proj1(proj2(D a b Ia Ib)) (eq_sym E)). }
assert(Inc:List.incl(List.app(List.map f1 path) (List.app(List.map f2 path) (List.map f3 path)))all).
{ intros y Y;rewrite !List.in_app_iff in Y;destruct Y as[Y|[Y|Y]];apply List.in_map_iff in Y as(a& <- &Ia);apply(A a Ia). }
pose proof(List.NoDup_incl_length Two Inc)as Le;rewrite !List.length_app,!List.length_map in Le;lia.
Qed.
End QdYW.
Module Q23.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qbn Qfj Qds Qg3 Qlw QrN Q8A.
Import IRBackCapDecoderItems QMo QvH Qab Qk7 QKp Q7t.
Import QdYV QdYW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTu.
Section Walk.
Variable F:Type.
  Definition placed(s:state 64 F)pos node:=YOw YTH YQh(ValWord pos) (ValWord node)s.
Lemma placed_env s pos node nibs n:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)] ->env_is(placed s pos node) (walking pos node nibs n).
Proof.
intros E x v u A U;unfold walking,placed,YOw in*;cbn[set_var set_locals locals]in U;rewrite !FLOOKUP_UPDATE in U.
cbn[assoc]in A;change YTH with(strlit "node")in U;change YQh with(strlit "pos")in U.
destruct(Yc8 x(strlit "pos"))as[->|P];[destruct(decide _)as[Q|_];[discriminate Q|];destruct(decide _);congruence|].
destruct(Yc8 x(strlit "node"))as[->|N0];[destruct(decide _);congruence|].
destruct(decide _)as[Q|_];[congruence|];destruct(decide _)as[Q|_];[congruence|].
exact(E x v u A U).
Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. congruence. Qed.
Section Loop.
Variable s:state 64 F.
Variables(nibs:panSem.v 64) (n:word 64).
Definition W0:world:={|wm:=memory s;wg:=FLOOKUP(globals s)|}.
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YZF YBy).
Lemma loop_step pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YA loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YA loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YQb+4+h/\three_cells W0 node node').
Proof.
intros Le Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YA loop)with 4 in*.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YA loop)with 4 in W.
destruct(eval st YZF)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W;destruct(evaluate(YBy,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA YBy(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(placed_env s pos node nibs n E).
destruct(YlB8 F _ _ W0 pos node nibs n res j M' (YB4 F s)E' Le B nt J)as[Cap Next].
rewrite<-YaO,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIN YaIA YBy eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Ykh]in W;destruct(Yaz YA loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIH YQh YBy eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YQh(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yam YZF u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaO in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YTH)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIL;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YTH(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold placed;rewrite<-YaIJ;apply YaIK;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIE x(dec_clock st)u N0 P0 B).
unfold st,placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
exists pos',node',(clock u),a;split;[exact Le'|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition walk_cell i:=YaY9(i/(L+1)).
Definition walk_place i:word 64:=n2w(i mod(L+1)).
Lemma place_small i:w2n(walk_place i)=i mod(L+1).
Proof. unfold walk_place;rewrite w2n_n2w;apply N.mod_small;pose proof(Yi8 n)as B;unfold wrap in B;pose proof(N.mod_lt i(L+1)ltac:(lia));change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma placed_index(p a:word 64):ordinaryDomain a ->w2n p<=L ->exists i,i<YDu*(L+1) /\walk_cell i=a/\walk_place i=p.
Proof.
intros D Le;destruct(YaYA a D)as(c&Small& ->);exists(c*(L+1)+w2n p).
assert(Q:(c*(L+1)+w2n p)/(L+1)=c)by(rewrite N.add_comm,N.div_add,N.div_small by lia;lia).
assert(R:(c*(L+1)+w2n p)mod(L+1)=w2n p)by(rewrite N.add_comm,N.Div0.mod_add;apply N.mod_small;lia).
split;[|split;[unfold walk_cell;rewrite Q;reflexivity|unfold walk_place;rewrite R;apply n2w_w2n]].
clear -Small Le;generalize YDu L Small Le;intros m l S B;nia.
Qed.
  Definition YlBB:list(word 64*word 64):=List.map(fun i=>(walk_cell i,walk_place i)) (List.map N.of_nat(List.seq 0(N.to_nat(YDu*(L+1))))).
Lemma YlBC:N.of_nat(List.length YlBB)=YDu*(L+1).
Proof. unfold YlBB;rewrite !List.length_map,List.length_seq;apply N2Nat.id. Qed.
Lemma pair_in a p:ordinaryDomain a ->w2n p<=L ->List.In(a,p)YlBB.
Proof.
intros D Le;destruct(placed_index p a D Le)as(i&Small& <- & <-);unfold YlBB;apply List.in_map_iff;exists i;split;[reflexivity|].
apply List.in_map_iff;exists(N.to_nat i);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Definition stays(x:word 64*word 64):Prop:=w2n(snd x)<=L/\exists node',three_cells W0(fst x)node' /\ordinaryDomain node'.
Lemma YlBD a:ordinaryDomain a ->2<w2n a.
Proof. intro D;pose proof(YDy a D)as[A _];refine(N.lt_le_trans _ _ _ _ A);vm_compute;reflexivity. Qed.
Lemma YlBE(a b c:word 64):(a+c)%w=(b+c)%w ->a=b.
Proof. intro Eq0;pose proof(f_equal(fun x=>(x-c)%w)Eq0)as Q;cbv beta in Q;rewrite !WORD_ADD_SUB in Q;exact Q. Qed.
Lemma YlBF path:List.NoDup path ->(forall x,List.In x path ->stays x) ->3*N.of_nat(List.length path)<=YDu*(L+1).
Proof.
intros U St;rewrite<-YlBC.
apply(YlBA(fun x=>x) (fun x=>((fst x+n2w 40)%w,snd x)) (fun x=>((fst x+n2w 48)%w,snd x)));[exact U|..].
- intros x y _ _ Eq0;exact Eq0.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply YlBE in Ea;congruence.
- intros[a p] [b q]_ _ Eq0;cbn[fst snd]in Eq0;assert(Ea:=f_equal fst Eq0);assert(Eb:=f_equal snd Eq0);cbn[fst snd]in Ea,Eb;apply YlBE in Ea;congruence.
- intros x y X Y;destruct(St x X)as[_(x' & (_&_&_&X1&X2&X3) &Dx)],(St y Y)as[_(y' & (_&_&_&Y1&Y2&Y3) &Dy)].
pose proof(YlBD _ Dx)as Gx;pose proof(YlBD _ Dy)as Gy.
repeat split;intro Eq0;assert(Ea:=f_equal fst Eq0);cbn[fst]in Ea.
+rewrite Ea,Y2 in X1;apply(f_equal(@w2n 64))in X1;discriminate X1.
+rewrite Ea,Y3 in X1;subst y';change(w2n(n2w 2:word 64))with 2 in Gy;lia.
+rewrite Ea,Y3 in X2;subst y';change(w2n(n2w 0:word 64))with 0 in Gy;lia.
- intros[a p]X;destruct(St _ X)as[Lp(x' & (D1&D2&D3&_) &_)];cbn[fst snd]in*;repeat split;apply pair_in;assumption.
Qed.
Definition loop_total:N:=2*(8+P)+1000*L+(YQb+4)*(YDu*(L+1)/3).
Theorem walk_loop_work pos node f r t k:w2n pos<=L ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YA loop(set_clock f(placed s pos node))=Some k ->k<=loop_total.
Proof.
intros Le Run Nt W.
destruct(marked_walk YA loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L)stays(2*(8+P)+1000*L) (YQb+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact Le|exact Run|exact Nt|exact W|].
- clear -M E;intros[nd ps]g o v h Fits Run Nt W;unfold QdYW.YlB9 in*;cbn[fst snd]in*.
destruct(loop_step ps nd g o v h Fits Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lt&Run' &W' &Pay)];[left;lia|].
destruct Pay as[Pay|(-> &Pay&T)].
+right;exists(node',pos'),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|left;lia]]]].
+destruct(classic(ordinaryDomain node'))as[D'|Out].
*right;exists(node',ps),g',h';cbn[fst snd];split;[exact Le'|split;[exact Lt|split;[exact Run'|split;[exact W'|right;split;[split;[exact Fits|exists node';split;assumption]|lia]]]]].
*left;destruct(loop_step ps node' g' o v h' Le' Run' Nt W')as[B|(D2&_)];[unfold walk_round,YQb in*;lia|].
exfalso;apply Out;exact D2.
- pose proof(YlBF path Un St)as Third;cbn[snd]in Cost;unfold loop_total.
assert(N.of_nat(List.length path)<=YDu*(L+1)/3)by(apply N.div_le_lower_bound;lia).
assert((YQb+4)*N.of_nat(List.length path)<=(YQb+4)*(YDu*(L+1)/3))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
  Definition walk_total(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YQb+4)*(YDu*(L+1)/3)).
Theorem trie_walk_work(s:state 64 F)nibs n L:mapped s ->FLOOKUP(locals s)(strlit "nibs")=Some nibs ->Ya s(strlit "nlen")n ->w2n n<=L ->QbT.Ybq s(Yh guestFn_trie_walk) (walk_total L).
Proof.
intros M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YQh One(panLang.Const(n2w 0)) (Seq(While YZF YBy) (panLang.Return YaIQ)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YQb+4)*(YDu*(w2n n+1)/3)).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YQb+4)*(YDu*(L+1)/3)).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.div_le_mono;[discriminate|apply N.mul_le_mono_l,N.add_le_mono_r;exact Le]. }
enough(H:k<=2+(1+total+5)).
{ unfold walk_total;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YQb+4)*(YDu*(L+1)/3));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIQ))).
eapply Ypt;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIR;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YQh(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",nibs);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Yc8 x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];congruence|].
destruct(Yc8 x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen;congruence|discriminate A]. }
destruct(FLOOKUP(locals st)YTH)as[[[node]|fs|nm fs]|]eqn:NN.
2-4:assert(off:Yam YZF st=false)by(apply YaIL;unfold Ya;intros w Hw;rewrite NN in Hw;discriminate Hw);rewrite YaO in J;cbn[work_layer]in J;rewrite off in J;change(Some(4+0)=Some j)in J;apply some_eq in J;subst j;unfold total;clear;generalize(walk_round(w2n n)) (1000*w2n n) ((YQb+4)*(YDu*(w2n n+1)/3));intros a b c;lia.
assert(Init:st=set_clock(clock st) (placed st(n2w 0)node)).
{ unfold placed;rewrite<-YaIJ;apply YaIK;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
exact(walk_loop_work st nibs n M Env(n2w 0)node(clock st)res mid j ltac:(apply N.le_0_l)run nt J).
Qed.
  Definition walk_spec:spec:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>walk_total(w2n n)|_=>0 end) (fun _ _=>True).
Lemma walk_decl:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma walk_ok:@spec_ok F(strlit "trie_walk")walk_spec.
Proof.
apply Yhsp.
2:{ intros ps body sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K;destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ I)]. }
intros ps body sh D s vs M Ls Sh;rewrite walk_decl in D;injection D as<- <- <-.
destruct vs as[|a[|b[|c[|? ?]]]];try discriminate Sh;cbn[List.map snd]in Sh.
destruct c as[[n]|?|? ?];try discriminate Sh.
assert(Lk:env_is s(entry_env[(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)] [a;b;ValWord n])).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite Ls;apply list_env;[reflexivity|exact A]. }
apply(trie_walk_work s b n(w2n n)M);[| |apply N.le_refl].
- rewrite Ls;apply list_env;reflexivity.
- unfold Ya;rewrite Ls;apply list_env;reflexivity.
Qed.
  Definition YlBG:N:=7000.
Definition YlBH:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n);_]=>w2n n<=32/\(forall k,k<=YlBG ->kx k) /\forall v w' k,k<=YlBG ->kr v w' k|_=>False end.
Definition splitting(b0:N) (a n c:word 64) (l:env) (_:world) (k:N):Prop:=exists i,l=[(strlit "i",ValWord i);(strlit "key",ValWord a);(strlit "n",ValWord n);(strlit "out",ValWord c)] /\w2n i<=w2n n/\k<=b0+200*w2n i.
Lemma nib_ok:@spec_ok F(strlit "key_to_nibbles")YlBH.
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
apply(body_ok F[]60 _ _ _ _ _(specs_nil)D eq_refl);intros vs w kx kr Sh H.
destruct vs as[|a[|[[n]|?|? ?] [|c[|? ?]]]];try discriminate Sh;try contradiction;destruct a as[[a]|?|? ?];try discriminate Sh;destruct c as[[c]|?|? ?];try discriminate Sh;destruct H as(Le&Hx&Hr).
unfold guestFn_key_to_nibbles;open_step;walk;try solve[apply Hx;unfold after,YlBG;lia].
apply(Ye2(splitting 60 a n c)).
{ exists(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;unfold after;split;[apply N.le_0_l|lia]. }
intros l u k(i& -> &Li&Lk);reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlBG;lia].
all:try(apply(Ye2(splitting 80 a n c));[eexists;split;[reflexivity|split;[exact Li|unfold after;lia]]|]).
all:try match goal with|- goes _ _ _ _ _ _ _ _ _ _=>intros l' u' k' (i' & -> &Li' &Lk');reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlBG;lia|apply Hr;unfold YlBG;lia]end.
all:try(intros l' u' k' (i' & -> &Li' &Lk');reduce;walk;unfold after in*;tests;try solve[apply Hx;unfold YlBG;lia|apply Hr;unfold YlBG;lia]).
all:pose proof(Yi8 n).
- assert(S4:w2n(i+n2w 4)%w=w2n i+4)by(apply YMP;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S4 in*;split;lia].
- assert(S1:w2n(i'+n2w 1)%w=w2n i'+1)by(apply YMP;unfold wrap;lia).
eexists;split;[reflexivity|rewrite S1;split;lia].
Qed.
Definition lookup_table:specs:=[(strlit "key_to_nibbles",YlBH);(strlit "trie_walk",walk_spec)].
Definition walk64:N:=Eval vm_compute in walk_total 64.
Definition trie_lookup_price:N:=Eval vm_compute in walk64+7100.
Theorem trie_lookup_work:@Yb1 F YA(Yh guestFn_trie_lookup)trie_lookup_price.
Proof.
refine(Ypa F lookup_table 30 _[strlit "root";strlit "key_hash32"]_ _ _).
{ apply specs_cons;[exact nib_ok|apply specs_cons;[exact walk_ok|apply specs_nil]]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_trie_lookup,lookup_table,YlBH,walk_spec;open_step;walk.
all:unfold after in*.
all:try match goal with H:_<=walk_total(w2n(n2w 64)) |- _=>rewrite(Y1J 64 ltac:(reflexivity))in H;change(walk_total 64)with walk64 in H end.
all:unfold trie_lookup_price,walk64,YlBG in*;first[lia|vm_compute;discriminate].
Qed.
End Walk.
Eval vm_compute in(walk_total 64,trie_lookup_price).
End Q23.
Module QdYX.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qfj Qds Qg3 Qlw QrN Q8A.
Import IRBackCapDecoderItems QMo QvH Qab Qk7 Q7t.
Import QdYV QdYW.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices ordinaryDomain.
Import QdTu.
Import Qad QaQ Q23 QAr Qr9 QbTi QAT.
  Definition YlBI:N:=(2952790016-2701131776)/56.
Definition YlBJ(m:YxU)kinds live:Prop:=holds(Ylx kinds live)m/\ (forall n,live n ->w2n n+Yc6(kinds n)<=w2n Yy) /\ (forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kinds a)<=w2n b \/w2n b+Yc6(kinds b)<=w2n a).
Lemma YlBK:ordinaryDomain(n2w 0) ->False.
Proof. intro D;pose proof(proj1(YDy _ D))as A;vm_compute in A;apply A;reflexivity. Qed.
Section Walk.
Variable F:Type.
Local Abbreviation placed:=(Q23.placed F).
Section Loop.
Variable s:state 64 F.
Variables(nb n:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop).
Local Abbreviation nibs:=(ValWord nb).
Local Abbreviation W0:=(Q23.W0 F s).
Hypothesis M:mapped s.
Hypothesis E:env_is s[(strlit "nibs",nibs);(strlit "nlen",ValWord n)].
Hypothesis Fixed:FLOOKUP(locals s)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals s)(strlit "nlen")=Some(ValWord n).
Hypothesis Graph:holds(Ylx kinds live)(memory s).
Hypothesis Key:YzC s nb(w2n n).
Hypothesis Below:forall x,live x ->w2n x+Yc6(kinds x)<=w2n Yy.
Hypothesis Apart:forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kinds a)<=w2n b \/w2n b+Yc6(kinds b)<=w2n a.
Local Abbreviation L:=(w2n n).
Local Abbreviation P:=(walk_round L).
Local Abbreviation loop:=(While YZF YBy).
Lemma graph_step pos node f r t k:w2n pos<=L ->YfX live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YA loop(set_clock f(placed s pos node))=Some k ->k<=8+P \/ordinaryDomain node/\exists pos' node' f' h,w2n pos'<=L/\YfX live node' /\f'<f/\evaluate(loop,set_clock f' (placed s pos' node'))=(r,t) /\ source_work YA loop(set_clock f' (placed s pos' node'))=Some h/\(k+1000*w2n pos<=h+1000*w2n pos' \/pos'=pos/\k<=YQb+4+h/\three_cells W0 node node').
Proof.
intros Le Lv Run Nt W;set(st:=set_clock f(placed s pos node))in*.
change(YA loop)with 4 in*.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
change(YA loop)with 4 in W.
destruct(eval st YZF)as[[[v]|xs|nm xs]|]eqn:Gd;try solve[left;injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Nz;cbn[negb andb]in W,Run;[left;injection W as<-;lia|].
destruct(clock st=?0)eqn:Z;[left;injection W as<-;lia|apply N.eqb_neq in Z].
assert(Vz:v<>n2w 0)by(intro Q;apply(proj2(bool_decide_spec _))in Q;rewrite Q in Nz;discriminate Nz).
cbn[andb negb]in W;destruct(evaluate(YBy,dec_clock st))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA YBy(dec_clock st))as[j J].
assert(M':mapped(dec_clock st))by exact M.
assert(E':env_is(dec_clock st) (walking pos node nibs n))by exact(Q23.placed_env F s pos node nibs n E).
destruct(YlB8 F _ _ W0 pos node nibs n res j M' (YB4 F s)E' Le B nt J)as[Cap Next].
rewrite<-YaO,J in W.
destruct res as[res|].
{ left;destruct res;try(exfalso;exact(YaIN YaIA YBy eq_refl _ _ B));change(Some(4+(j+0))=Some k)in W;apply some_eq in W;subst k;clear -Cap;lia. }
destruct(Next eq_refl)as(D&pos' &node' &Eu&Le' &Pay).
cbn[Ykh]in W;destruct(Yaz YA loop u)as[a A];rewrite A in W;change(Some(4+(j+a))=Some k)in W;apply some_eq in W;subst k.
destruct(YaIH YQh YBy eq_refl(dec_clock st)u)as[np NP];[|exact B|].
{ exists pos;unfold Ya,st,Q23.placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(np=pos')as ->by(assert(Q:ValWord np=ValWord pos')by(refine(Eu YQh(ValWord pos')_ _ NP);reflexivity);injection Q;auto).
pose proof(evaluate_clock _ _ _ _ B)as Less;cbn[clock dec_clock set_clock]in Less;change(clock st)with f in Less,Z.
assert(Stop:Yam YZF u=false ->4+(j+a)<=8+P).
{ intro Off;rewrite YaO in A;cbn[work_layer]in A;rewrite Off in A;change(Some(4+0)=Some a)in A;apply some_eq in A;subst a;clear -Cap;lia. }
destruct(FLOOKUP(locals u)YTH)as[[[nn]|fs|nm fs]|]eqn:NN.
2-4:left;apply Stop,YaIL;unfold Ya;intros x H;rewrite NN in H;discriminate H.
assert(nn=node')as ->by(assert(Q:ValWord nn=ValWord node')by(refine(Eu YTH(ValWord node')_ _ NN);reflexivity);injection Q;auto).
right;split;[exact D|].
assert(U:u=set_clock(clock u) (placed s pos' node')).
{ unfold Q23.placed;rewrite<-YaIJ;apply YaIK;[exact(walk_frame(dec_clock st)u None(proj1 M')B)| |exact NP|exact NN].
intros x N0 P0;rewrite(YaIE x(dec_clock st)u N0 P0 B).
unfold st,Q23.placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Cv:YfX live node').
{ assert(Cu:YgFp(dec_clock st)live nb n).
{ exists node,pos;unfold Ya,st,Q23.placed,YOw;cbn[dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split; [exact Lv|exact Le|rewrite(proj1 Fixed);reflexivity|rewrite(proj2 Fixed);reflexivity]. }
destruct(YgG1(dec_clock st)u kinds live nb n v(proj1 M')Graph Key Cu Gd Vz B)as(x&y&Nx&Lx&_).
unfold Ya in Nx;change(strlit "node")with YTH in Nx;rewrite NN in Nx;injection Nx as ->;exact Lx. }
exists pos',node',(clock u),a;split;[exact Le'|split;[exact Cv|split;[lia|split;[rewrite<-U;exact Run|split;[rewrite<-U;exact A|]]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[reflexivity|split;[lia|exact T]]].
Qed.
Definition still(x:word 64*word 64):Prop:=w2n(snd x)<=L/\ordinaryDomain(fst x) /\live(fst x) /\kinds(fst x)=extension_block.
Definition YlBL(x:word 64*word 64):N:=(w2n(fst x)-2701131776)/56*(L+1)+w2n(snd x).
Lemma YlBM x:still x ->YlBL x<YlBI*(L+1).
Proof.
destruct x as[a p];intros(Lp&D&Lv&K);unfold YlBL;cbn[fst snd]in*.
pose proof(proj1(YDy _ D))as Low;pose proof(Below a Lv)as High;rewrite K in High;cbn[Yc6]in High.
change(2701131776<=w2n a)in Low;change(w2n a+56<=2952790016)in High.
assert(Q:(w2n a-2701131776)/56+1<=YlBI).
{ unfold YlBI;replace((w2n a-2701131776)/56+1)with((w2n a-2701131776+1*56)/56)by(rewrite N.div_add by discriminate;reflexivity);apply N.div_le_mono;[discriminate|lia]. }
clear -Lp Q;revert Lp Q;generalize((w2n a-2701131776)/56)YlBI L(w2n p);intros u v l q;nia.
Qed.
Lemma YlBN x y:x+56<=y ->x/56<y/56.
Proof. intro H;apply N.lt_le_trans with((x+1*56)/56);[rewrite N.div_add by discriminate;lia|apply N.div_le_mono;[discriminate|lia]]. Qed.
Lemma YlBO x y:still x ->still y ->YlBL x=YlBL y ->x=y.
Proof.
destruct x as[a p],y as[b q];intros(Lp&D&Lv&K) (Lq&D' &Lv' &K')Eq;unfold YlBL in Eq;cbn[fst snd]in*.
pose proof(proj1(YDy _ D))as Low;pose proof(proj1(YDy _ D'))as Low';change(2701131776<=w2n a)in Low;change(2701131776<=w2n b)in Low'.
assert(Both:(w2n a-2701131776)/56=(w2n b-2701131776)/56/\w2n p=w2n q).
{ clear -Lp Lq Eq;revert Lp Lq Eq;generalize((w2n a-2701131776)/56) ((w2n b-2701131776)/56)L(w2n p) (w2n q);intros u v l x y;intros;assert(u=v)by nia;subst;lia. }
destruct Both as[Qa Qp];assert(p=q)as ->by(rewrite<-(n2w_w2n p),<-(n2w_w2n q),Qp;reflexivity).
destruct(classic(a=b))as[->|N0];[reflexivity|exfalso].
destruct(Apart a b Lv Lv' N0)as[H|H];rewrite ?K,?K' in H;cbn[Yc6]in H.
- pose proof(YlBN(w2n a-2701131776) (w2n b-2701131776)ltac:(lia));lia.
- pose proof(YlBN(w2n b-2701131776) (w2n a-2701131776)ltac:(lia));lia.
Qed.
Lemma still_count path:List.NoDup path ->(forall x,List.In x path ->still x) ->N.of_nat(List.length path)<=YlBI*(L+1).
Proof.
intros U St;set(all:=List.map N.of_nat(List.seq 0(N.to_nat(YlBI*(L+1))))).
assert(Len:List.length all=N.to_nat(YlBI*(L+1)))by(unfold all;rewrite List.length_map,List.length_seq;reflexivity).
assert(Nd:List.NoDup(List.map YlBL path)).
{ clear Len all;induction U as[|x l Out U IH];[constructor|cbn[List.map];constructor].
- intro I;apply List.in_map_iff in I as(y&Eq&Iy);apply Out;rewrite<-(YlBO y x(St y(or_intror Iy)) (St x(or_introl eq_refl))Eq);exact Iy.
- apply IH;intros y I;apply St;right;exact I. }
pose proof(List.NoDup_incl_length Nd(l':=all))as Le;rewrite List.length_map,Len in Le.
assert(Inc:List.incl(List.map YlBL path)all).
{ intros c I;apply List.in_map_iff in I as(x& <- &Ix);pose proof(YlBM x(St x Ix))as B.
apply List.in_map_iff;exists(N.to_nat(YlBL x));split;[apply N2Nat.id|apply List.in_seq;lia]. }
specialize(Le Inc);lia.
Qed.
Definition graph_total:N:=2*(8+P)+1000*L+(YQb+4)*(YlBI*(L+1)).
Theorem graph_loop_work pos node f r t k:w2n pos<=L ->YfX live node ->evaluate(loop,set_clock f(placed s pos node))=(r,t) ->r<>Some TimeOut ->source_work YA loop(set_clock f(placed s pos node))=Some k ->k<=graph_total.
Proof.
intros Le Lv Run Nt W.
destruct(marked_walk YA loop(fun x:word 64*word 64=>placed s(snd x) (fst x)) (fun x=>w2n(snd x)<=L/\YfX live(fst x))still(2*(8+P)+1000*L) (YQb+4) (fun x=>1000*w2n(snd x)))with(fuel:=f) (x:=(node,pos)) (r:=r) (t:=t) (k:=k)as(path&Un&St&Cost);[|exact(conj Le Lv)|exact Run|exact Nt|exact W|].
- clear -M E Graph Key Fixed;intros[nd ps]g o v h[Fits Lv]Run Nt W;unfold QdYW.YlB9 in*;cbn[fst snd]in*.
destruct(graph_step ps nd g o v h Fits Lv Run Nt W)as[B|(D0&pos' &node' &g' &h' &Le' &Lv' &Lt&Run' &W' &Pay)];[left;lia|].
right;exists(node',pos'),g',h';cbn[fst snd];split;[exact(conj Le' Lv')|split;[exact Lt|split;[exact Run'|split;[exact W'|]]]].
destruct Pay as[Pay|(-> &Pay&T)];[left;lia|right;split;[|lia]].
split;[exact Fits|cbn[fst];split;[exact D0|]].
destruct T as(_&_&_&Tag&_);destruct Lv as[->|Lv];[exfalso;exact(YlBK D0)|split;[exact Lv|]].
destruct(Graph nd Lv)as(Tg&_);unfold YgM,Q23.W0 in Tag;cbn[wm]in Tag.
assert(Same:Ynl(kinds nd)=n2w 2)by(rewrite<-Tg;exact Tag);destruct(kinds nd);[discriminate(f_equal w2n Same)..|reflexivity|discriminate(f_equal w2n Same)].
- pose proof(still_count path Un St)as Third;cbn[snd]in Cost;unfold graph_total.
assert((YQb+4)*N.of_nat(List.length path)<=(YQb+4)*(YlBI*(L+1)))by(apply N.mul_le_mono_l;assumption).
lia.
Qed.
End Loop.
Definition graph_price(L:N):N:=20+(2*(8+walk_round L)+1000*L+(YQb+4)*(YlBI*(L+1))).
Theorem graph_walk_work(s:state 64 F)nb n L kinds live root:YlBJ(memory s)kinds live ->YfX live root ->Ya s(strlit "node")root ->YzC s nb(w2n n) ->mapped s ->Ya s(strlit "nibs")nb ->Ya s(strlit "nlen")n ->w2n n<=L ->QbT.Ybq s(Yh guestFn_trie_walk) (graph_price L).
Proof.
intros(Graph&Below&Apart)Lr Nr Key M Nibs Nlen Le r t k E good W.
change(Yh guestFn_trie_walk)with(Dec YQh One(panLang.Const(n2w 0)) (Seq(While YZF YBy) (panLang.Return YaIQ)))in E,W.
set(total:=2*(8+walk_round(w2n n))+1000*w2n n+(YQb+4)*(YlBI*(w2n n+1))).
assert(Mono:total<=2*(8+walk_round L)+1000*L+(YQb+4)*(YlBI*(L+1))).
{ unfold total;clear -Le;assert(R:walk_round(w2n n)<=walk_round L).
{ unfold walk_round;apply N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
repeat apply N.add_le_mono.
- apply N.mul_le_mono_l,N.add_le_mono_l;exact R.
- apply N.mul_le_mono_l;exact Le.
- apply N.mul_le_mono_l,N.mul_le_mono_l,N.add_le_mono_r;exact Le. }
enough(H:k<=2+(1+total+5)).
{ unfold graph_price;revert Mono;generalize(2*(8+walk_round L)+1000*L+(YQb+4)*(YlBI*(L+1)));clearbody total;clear -H;intros m Mono;lia. }
change(k<=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+total+(1+operand_steps YaIQ))).
eapply Ypt;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as<-.
eapply YaIR;[|exact B|exact ok|exact H].
intros res mid j run nt J.
set(st:=set_var YQh(ValWord(n2w 0))s)in*.
assert(Env:env_is st[(strlit "nibs",ValWord nb);(strlit "nlen",ValWord n)]).
{ intros x a b A U;unfold st in U;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;cbn[assoc]in A.
destruct(Yc8 x(strlit "nibs"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nibs;congruence|].
destruct(Yc8 x(strlit "nlen"))as[->|_];[destruct(decide _)as[Q|_]in U;[discriminate Q|];unfold Ya in Nlen,Nibs;congruence|discriminate A]. }
assert(NN:FLOOKUP(locals st)YTH=Some(ValWord root)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|exact Nr]. }
assert(Init:st=set_clock(clock st) (placed st(n2w 0)root)).
{ unfold Q23.placed;rewrite<-YaIJ;apply YaIK;[reflexivity|intros;reflexivity| |exact NN].
unfold Ya,st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. }
rewrite Init in run,J.
assert(Fx:FLOOKUP(locals st)(strlit "nibs")=Some(ValWord nb) /\FLOOKUP(locals st)(strlit "nlen")=Some(ValWord n)).
{ unfold st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;(destruct(decide _)as[Q|_];[discriminate Q|assumption]). }
exact(graph_loop_work st nb n kinds live M Env Fx Graph Key Below Apart(n2w 0)root(clock st)res mid j ltac:(apply N.le_0_l)Lr run nt J).
Qed.
End Walk.
Definition graph_64:N:=Eval vm_compute in graph_price 64.
Print graph_64.
End QdYX.
Module QdYY.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QN QT Qds QeC Qhc Qfo QmY Qg3 QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlBP:N:=Eval vm_compute in Q23.trie_lookup_price.
Definition YlBQ:specs:=[(strlit "heap_mark",Ye4 100);(strlit "alloc",Ye4 100);(strlit "heap_release",Ye4 100); (strlit "keccak256",priced sharp_price YkQQ);(strlit "trie_lookup",Ye4 YlBP)].
Lemma YlBR F:@specs_ok F YlBQ.
Proof.
unfold YlBQ;apply specs_cons;[apply YhxL|apply specs_cons;[apply YKj|apply specs_cons;[apply YhxM|]]].
apply specs_cons;[apply keccak_spec|].
apply specs_cons;[eapply(Yt8 F _ _ _ _ _);[look_up|exact(Q23.trie_lookup_work F)]|].
apply specs_nil.
Qed.
Definition hash_steps:N:=Eval vm_compute in sharp_steps 20.
Lemma YlBS:sharp_steps(w2n(n2w 20:word 64))=hash_steps.
Proof. vm_compute;reflexivity. Qed.
Definition leaf_steps:N:=Eval vm_compute in YlBP+hash_steps+2000.
Local Opaque sharp_steps.
Theorem YRQ F:@Yb1 F YA(Yh guestFn_ws_account_leaf)leaf_steps.
Proof.
refine(Ypa F YlBQ 30 _[strlit "addr"]_(YlBR F)_).
intros vs w L;destruct vs as[|a[|? ?]];try discriminate L;clear L.
unfold guestFn_ws_account_leaf,YlBQ;open_step;walk.
all:unfold after in*;cbn[sharp_price]in*.
all:try match goal with H:_<=sharp_steps _|- _=>rewrite YlBS in H end.
all:unfold leaf_steps,hash_steps,YlBP in*;lia.
Qed.
Print leaf_steps.
Print Assumptions YRQ.
End QdYY.
Module QJe.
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
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr Qr9 QAT.
Import alist finite_map.
Import QdYX QnR Qqj QcB Qc1 Qbe.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Rules.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma flat_seq s p q a b:work s p a ->(forall u,evaluate(p,s)=(None,u) ->work u q b) ->work s(Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J).
pose proof(Q u eq_refl _ _ _ E Nt Hw).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma flat_bind s key sh f args q a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->work(set_var key v(set_locals(locals s)z))q b) ->work s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
destruct(andb _ _)eqn:Sh;[|injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+(a+b))end;lia].
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q _ _ _ _ _ En B o2 y h Qe good Hw)as X2 end.
injection W as<-;lazymatch goal with|-?m+_<=_=>change(m+(j+h)<=m+(a+b))end;lia.
Qed.
Lemma flat_call s kind f args a:kind=None \/kind=Some(None,None) -> (forall body ls rt,QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body a) ->work s(panLang.Call kind f args) (YA(panLang.Call kind f args)+a).
Proof.
intros Kd P r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ B Good J)as X.
destruct Kd as[->| ->];destruct o as[res|];try destruct res;cbn beta iota in W;injection W as<-;lazymatch goal with|-?m+(_+0)<=_=>change(m+(j+0)<=m+a)end;lia.
Qed.
  Lemma YlBT f(Sp:spec)s args body ls rt n:@Qds.spec_ok F f Sp ->mapped s ->QJ.entry_call s f args body ls rt -> (forall vs w,extra.OPT_MMAP(eval s)args=Some vs ->Sp vs w(fun k=>k<=n) (fun _ _ k=>k<=n)) ->work(set_locals ls(dec_clock s))body n.
Proof.
intros Ok M(vs&Args&L&_)Pre r t k E Nt W.
rewrite(proj1 M)in L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool eqn:Q in L;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Q as[_ Q];apply bool_decide_spec in Q.
assert(Sh:List.map snd ps=List.map(shape_of(a:=64))vs)by(clear -Q;induction Q as[|p v ps vs H Q IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]]).
pose proof(Ok _ _ _ D _ _ vs _ _(M:mapped(set_locals(FEMPTY|++ZIP(map fst ps,vs)) (dec_clock s))) (YB4 F _)eq_refl Sh(Pre vs _ Args)r t k E Nt W)as H.
destruct r as[[]|];try exact H;destruct H as(w' &_&H);exact H.
Qed.
Lemma YlBU f s args body ls rt n:@Qds.spec_ok F f(Ye4 n) ->mapped s ->QJ.entry_call s f args body ls rt ->work(set_locals ls(dec_clock s))body n.
Proof. intros Ok M En;apply(YlBT f _ s args body ls rt n Ok M En);intros vs w _;split;[intros k H;exact H|intros _ _ k H _;exact H]. Qed.
End Rules.
Import Qan Qaa.
Open Scope N_scope.
  Definition slab_forest {F}(s:state 64 F)(ws top child nib:word 64)kinds live:Prop:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)YaF=Some(ValWord nib) /\ Yb5 s YcZ YcY YG/\ memory s(ws+n2w 24)%w=Word child/\holds(Ylx kinds live)(memory s) /\ (YfX live child/\(forall n,live n ->w2n ws+40<=w2n n/\w2n n+Yc6(kinds n)<=w2n top) /\ (forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kinds a)<=w2n b \/w2n b+Yc6(kinds b)<=w2n a) /\ w2n ws+40<=w2n top/\w2n top<=w2n Yy/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws).
Definition YiO:list mlstring:=[strlit "ws";YaF;strlit "keccak_st";strlit "keccak_pad"].
Lemma YlBV kinds live top a(n:word 64):live n ->w2n n+Yc6(kinds n)<=w2n(top:word 64) -> (a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=QyY.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n top.
Proof.
intros Lv Fit At;pose proof(w2n_lt top)as T;destruct At as[->|Field].
- destruct(kinds n);cbn[Yc6]in Fit;lia.
- destruct(kinds n);cbn[Yc6]in Fit;try contradiction.
+subst a;rewrite Yq by lia;lia.
+destruct Field as(i&Small& ->);unfold QyY.slot_address;rewrite Yq by lia;lia.
Qed.
Lemma slab_move {F}(s t:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live -> (forall key,List.In key YiO ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a:word 64,w2n ws+24<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->slab_forest t ws top child nib kinds live.
Proof.
intros(W&N& (K1&K2&K) &C&G&R)Gl Me.
pose proof R as(_&Fit&_&Room&_);pose proof(w2n_lt top)as T.
split;[rewrite Gl by(cbn;tauto);exact W|split;[rewrite Gl by(cbn;tauto);exact N|split]].
{ split;[rewrite Gl by(cbn;tauto);exact K1|split;[rewrite Gl by(cbn;tauto);exact K2|exact K]]. }
split;[rewrite Me;[exact C|rewrite Yq by lia;lia|rewrite Yq by lia;lia]|split;[|exact R]].
apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(Lo&Hi);destruct(YlBV kinds live top a n Lv Hi At)as(X&Y);apply Me;lia.
Qed.
Lemma slab_graph {F}(s:state 64 F)ws top child nib kinds live:slab_forest s ws top child nib kinds live ->YlBJ(memory s)kinds live.
Proof.
intros(_&_&_&_&G&_&Fit&Apart&_&Lim&_);split;[exact G|split;[|exact Apart]].
intros n Lv;pose proof(proj2(Fit n Lv));lia.
Qed.
End QJe.
Module Q9R.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw Qg3 QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3 QaY QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab QKp Q7t.
Import Qaj Qam Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qc1 Q9k Qbe QVE.
Import Qad QbIt QCw QVE QaY Qbe Q9k QAT Q23 QdYX QdYY QJe Qae QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Section Leaf.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Local Abbreviation kept:=(@QaY.discard).
Lemma work_most(s:state 64 F)p a b:work s p a ->a<=b ->work s p b.
Proof. intros H Le r t k E Nt W;exact(N.le_trans _ _ _(H r t k E Nt W)Le). Qed.
Lemma flat_return(s:state 64 F)e:work s(panLang.Return e) (YA(panLang.Return e:prog 64)).
Proof. intros r t k _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;apply N.le_refl. Qed.
Lemma look_known:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(lookb,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma nibs_known:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma steps_known:FLOOKUP Yi(strlit "trie_walk")=Some([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(Yh guestFn_trie_walk,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  Lemma entered(s:state 64 F)f args body ls rt ps b sh vs:panSem.code s=Yi ->FLOOKUP Yi f=Some(ps,(b,sh)) ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->body=b/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof.
intros C D Ev(vs0&Args&L&_);rewrite Ev in Args;injection Args as<-;rewrite C in L;unfold lookup_code in L;rewrite D in L.
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;reflexivity.
Qed.
Lemma loaded_field(u:state 64 F)ws v:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) ->eval u(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]))=Some v ->v=panSem.Val(memory u(ws+n2w 24)%w).
Proof.
intros W E.
assert(A:eval u(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)])=Some(ValWord(ws+n2w 24)%w)).
{ exact(YdQ u(strlit "ws")ws 24 W). }
cbn[eval]in E;cbn[eval]in A;rewrite A in E;cbn in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition look_price:N:=Eval vm_compute in YlBG+graph_64+100.
Theorem look_forest_work(e:state 64 F)ws top child nib kinds live key:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "root")child ->Ya e(strlit "key_hash32")key ->work e lookb look_price.
Proof.
intros M Fo Rt Ky;pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lim&Fr&Nw).
pose proof(w2n_lt ws)as Tw.
refine(work_most e _ _ _(flat_seq e _ _ _ _(flat_call e _ _ _ _(or_intror eq_refl)_)_)_).
- intros body ls rt En.
refine(YlBT(strlit "key_to_nibbles")_ e _ body ls rt YlBG(nib_ok F)M En _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"))in Q;unfold Ya in Ky;rewrite Ky in Q.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaF)in Q;rewrite N0 in Q.
change(eval e(panLang.Const(n2w 32)))with(Some(ValWord(n2w 32:word 64)))in Q;injection Q as<-;cbn[YlBH].
split;[vm_compute;discriminate|split;[intros k H;exact H|intros _ _ k H;exact H]].
- intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M).
assert(Args:extra.OPT_MMAP(eval e) [Var Local(strlit "key_hash32");panLang.Const(n2w 32);Var Global(strlit "mpt_nib_scratch")]=Some[ValWord key;ValWord(n2w 32);ValWord nib]).
{ cbn[extra.OPT_MMAP];change(eval e(Var Local(strlit "key_hash32")))with(FLOOKUP(locals e)(strlit "key_hash32"));unfold Ya in Ky;rewrite Ky.
change(eval e(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals e)YaF);rewrite N0;reflexivity. }
destruct(Qjy.call_none _ _ _ _ Eu)as(b&ls&rt&v&z&En&Run&Back).
destruct(entered e _ _ b ls rt _ _ _ _(proj1 M)nibs_known Args En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e0:=x)in Run end.
assert(O0:Ya e0(strlit "out")nib)by reflexivity.
assert(L0:Ya e0(strlit "n")(n2w 32))by reflexivity.
destruct(YaGK e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(change(w2n(n2w 32:word 64))with 32;lia)Run)as(Gz&Mz).
pose proof(YcEO e0 z nib(n2w 32)v O0 L0 ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)Run)as Pz.
change(2*w2n(n2w 32:word 64))with 64 in Mz,Pz.
assert(Gu:globals u=globals e)by(rewrite Back;exact Gz).
assert(Mm:forall a:word 64,w2n ws+24<=w2n a ->memory u a=memory e a)by(intros a La;rewrite Back;refine(Mz a(or_intror _));clear -Nw La;lia).
assert(Lu:locals u=locals e)by(rewrite Back;reflexivity).
assert(Pu:YzC u nib 64).
{ rewrite Back;exact Pz. }
pose proof(slab_move e u ws top child nib kinds live Fo ltac:(intros q _;now rewrite Gu) (fun a La _=>Mm a La))as Fu.
refine(flat_call u _ _ _ _(or_introl eq_refl)_);intros body ls2 rt2 En2.
assert(Args2:extra.OPT_MMAP(eval u) [Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");panLang.Const(n2w 64)]=Some[ValWord child;ValWord nib;ValWord(n2w 64)]).
{ cbn[extra.OPT_MMAP];change(eval u(Var Local(strlit "root")))with(FLOOKUP(locals u)(strlit "root"));rewrite Lu;unfold Ya in Rt;rewrite Rt.
change(eval u(Var Global(strlit "mpt_nib_scratch")))with(FLOOKUP(globals u)YaF);rewrite Gu,N0;reflexivity. }
destruct(entered u _ _ body ls2 rt2 _ _ _ _(proj1 Mu)steps_known Args2 En2)as(-> & ->).
match goal with|- QbT.Ybq ?x _ _=>set(e2:=x)end.
exact(graph_walk_work F e2 nib(n2w 64)64 kinds live child(slab_graph u ws top child nib kinds live Fu)Lc eq_refl Pu Mu eq_refl eq_refl ltac:(vm_compute;discriminate)).
- vm_compute;discriminate.
Qed.
Lemma alloc_known:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Definition leaf_price:N:=Eval vm_compute in look_price+hash_steps+1000.
Lemma globals_step(s z:state 64 F):Yx z=Yx s ->memory z=memory s/\globals z=globals s.
Proof. intro E;split;[exact(f_equal fst E)|exact(f_equal snd E)]. Qed.
Theorem leaf_forest_work(e:state 64 F)ws top child nib kinds live hp addr:mapped e ->slab_forest e ws top child nib kinds live ->Ya e(strlit "addr")addr ->Yn e hp ->w2n top<=w2n hp ->w2n hp<=w2n Yy ->work e leafb leaf_price.
Proof.
intros M Fo Ad Hp Top Lim.
pose proof Fo as(W&N0&K&Cc&G&Lc&Fit&Apart&Room&Lt&Fr&Nw).
refine(work_most e _ _ _(flat_bind e _ _ _ _ _ _ _ _ _)_).
{ intros body ls rt En;exact(YlBU(strlit "heap_mark")e _ body ls rt 100(YhxL F)M En). }
{ intros body ls rt v z En Run.
destruct(mark_run e z body ls rt v(proj1 M)En Run)as(_&Mg);destruct(globals_step e z Mg)as(Mz&Gz).
set(s1:=set_var _ v(set_locals(locals e)z)).
assert(M1:mapped s1)by exact(YI _ _ _ _ Run M).
assert(G1:globals s1=globals e)by exact Gz.
assert(E1:memory s1=memory e)by exact Mz.
refine(flat_bind s1 _ _ _ _ _ _ _ _ _).
{ intros b1 l1 r1 En1;exact(YlBU(strlit "alloc")s1 _ b1 l1 r1 100(YKj F)M1 En1). }
intros b1 l1 r1 v1 z1 En1 Run1.
destruct(entered s1(strlit "alloc") [panLang.Const(n2w 32)]b1 l1 r1 _ _ _[ValWord(n2w 32)] (proj1 M1)alloc_known eq_refl En1)as(-> & ->).
match type of Run1 with evaluate(_,?x)=_=>set(e1:=x)in Run1 end.
assert(L1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(Yd8 e1 z1(n2w 32)v1(proj1 M1)L1 Run1)as(p&Hp1&Grow&Q1& -> &Mz1&Gz1).
assert(p=hp)as ->.
{ change(FLOOKUP(globals s1)(strlit "heap_ptr")=Some(ValWord p))in Hp1;rewrite G1 in Hp1;unfold Yn in Hp;rewrite Hp in Hp1;now injection Hp1. }
specialize(Grow Lim);change(w2n(n2w 32:word 64))with 32 in Grow.
set(s2:=set_var _(ValWord hp) (set_locals(locals s1)z1)).
assert(M2:mapped s2)by exact(YI _ _ _ _ Run1 M1).
assert(E2:memory s2=memory e)by(transitivity(memory z1);[reflexivity|rewrite Mz1;exact E1]).
assert(G2:forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals s2)key=FLOOKUP(globals e)key).
{ intros key Ne;change(globals s2)with(globals z1);rewrite Gz1,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;apply Ne;congruence|].
change(FLOOKUP(globals s1)key=FLOOKUP(globals e)key);now rewrite G1. }
assert(F2:slab_forest s2 ws top child nib kinds live).
{ refine(slab_move e s2 ws top child nib kinds live Fo _(fun a _ _=>f_equal(fun m=>m a)E2)).
intros key I;apply G2;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(A2:FLOOKUP(locals s2)(strlit "addr")=Some(ValWord addr)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "addr")=Some(ValWord addr)).
rewrite !FLOOKUP_UPDATE;repeat destruct(decide _)as[Bad|_];try discriminate Bad;exact Ad. }
assert(H2:FLOOKUP(locals s2)(strlit "h")=Some(ValWord hp)).
{ change(FLOOKUP(FUPDATE(FUPDATE(locals e)(strlit "mark",v))(strlit "h",ValWord hp))(strlit "h")=Some(ValWord hp)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction]. }
refine(flat_seq s2 _ _ _ _(flat_call s2 _ _ _ _(or_intror eq_refl)_)_).
{ intros b3 l3 r3 En3.
refine(YlBT(strlit "keccak256")_ s2 _ b3 l3 r3 hash_steps(keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
change(eval s2(Var Local(strlit "addr")))with(FLOOKUP(locals s2)(strlit "addr"))in Q;rewrite A2 in Q.
change(eval s2(Var Local(strlit "h")))with(FLOOKUP(locals s2)(strlit "h"))in Q;rewrite H2 in Q.
change(eval s2(panLang.Const(n2w 20)))with(Some(ValWord(n2w 20:word 64)))in Q;injection Q as<-;unfold priced;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H(N.eq_le_incl _ _ YlBS)). }
intros u Eu.
assert(Mu:mapped u)by exact(YI _ _ _ _ Eu M2).
pose proof(YfP0 s2 u _ _(proj1 M2)Eu)as Gu.
destruct(Qjy.call_none _ _ _ _ Eu)as(_&_&_&_&zu&_&_&Back).
assert(Lu:locals u=locals s2)by(rewrite Back;reflexivity).
pose proof F2 as(W2&_& (Ks&Kp&Als&Alp&Sp1&Sp2) &_).
assert(Fu:slab_forest u ws top child nib kinds live).
{ refine(slab_move s2 u ws top child nib kinds live F2(fun key _=>f_equal(fun g=>FLOOKUP g key)Gu)_).
intros a La Ha.
refine(Ybnh s2 u(Var Local(strlit "addr")) (panLang.Const(n2w 20)) (Var Local(strlit "h"))_ _ hp(n2w 20)a(proj1 M2)Ks Kp H2 eq_refl Als Alp _ _ _ _ Eu);pose proof(w2n_lt Yy);lia. }
pose proof Fu as(Wu&_&_&Cu&_).
refine(flat_bind u _ _ _ _ _ _ _ _ _).
{ intros b4 l4 r4 En4.
assert(Args4:extra.OPT_MMAP(eval u) [panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 24)]);Var Local(strlit "h")]=Some[ValWord child;ValWord hp]).
{ destruct En4 as(vs4&Av&_);cbn[extra.OPT_MMAP]in Av|- *.
destruct(eval u(panLang.Load One _))as[c|]eqn:Ec;[|discriminate Av].
pose proof(loaded_field u ws c Wu Ec)as ->;rewrite Cu;clear Av.
change(eval u(Var Local(strlit "h")))with(FLOOKUP(locals u)(strlit "h"));rewrite Lu,H2;reflexivity. }
destruct(entered u _ _ b4 l4 r4 _ _ _ _(proj1 Mu)look_known Args4 En4)as(-> & ->).
match goal with|- QbT.Ybq ?x _ _=>set(e4:=x)end.
refine(look_forest_work e4 ws top child nib kinds live hp Mu _ eq_refl eq_refl);exact Fu. }
intros b4 l4 r4 v4 z4 En4 Run4.
set(s5:=set_var _ v4(set_locals(locals u)z4)).
assert(M5:mapped s5)by exact(YI _ _ _ _ Run4 Mu).
refine(flat_seq s5 _ _ _ _(flat_call s5 _ _ _ _(or_intror eq_refl)_)_).
{ intros b5 l5 r5 En5;exact(YlBU(strlit "heap_release")s5 _ b5 l5 r5 100(YhxM F)M5 En5). }
intros u5 _;apply flat_return. }
vm_compute;discriminate.
Qed.
End Leaf.
Print look_price. Print leaf_price.
End Q9R.
Module QdYZ.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx Qa8 QrN Q8A QdXz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb1 F YA(Yh guestFn_rlp_list_count) (count_steps YgD).
Proof.
refine(Ypa F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YgD in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydq F(YaI decode_table).
Proof.
apply set_price;[exact(YSt 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Yda(YaI decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb1 F YA(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Yda _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YgD,item_cost,decode_cost).
End QdYZ.
Module QdYa.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 Qk7 QrN Q8A QdXz QdYZ QJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi source_work affine_prices.
  Definition item_slice(n:N):N:=1000+count_steps n.
Definition YlBW(n:N):N:=item_slice n+1000.
Lemma YlBX p n:p<wrap ->n<=wrap ->YiW p 0 n<=n.
Proof. intros;span_facts;lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. intro H;unfold count_steps;apply N.add_le_mono_l,N.mul_le_mono_l;exact H. Qed.
Lemma YlBY(p len n:word 64)k:w2n n<=w2n len ->k<=count_steps(YiW(w2n p)0(w2n n)) ->k<=count_steps(w2n len).
Proof.
intros Le K;refine(N.le_trans _ _ _ K(count_mono _ _(N.le_trans _ _ _(YlBX _ _(Yi8 p) (N.lt_le_incl _ _(Yi8 n)))Le))).
Qed.
Lemma YlBZ(len n:word 64):len<>n2w 0 ->w2n n<=w2n(len-n2w 1)%w ->w2n n<=w2n len.
Proof.
intros Nz Le;assert(P:0<w2n len).
{ destruct(N.eq_dec(w2n len)0)as[E|E];[exfalso;apply Nz;rewrite<-(n2w_w2n len),E;reflexivity|lia]. }
rewrite(QDr.one_less len P)in Le;lia.
Qed.
Lemma YlBa(a b:word 64):(if asm.word_cmp Lower a b then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n b<=w2n a.
Proof. intro H;tests;numbers;lia. Qed.
Lemma YlBb(a b:word 64):(if asm.word_cmp Equal a b then n2w 1 else n2w 0:word 64)=n2w 0 ->a<>b.
Proof. intros H E;subst;tests;numbers;congruence. Qed.
Lemma YlBc(a b n:word 64):w2n b<=w2n a ->w2n n<=w2n(a-b)%w ->w2n n<=w2n a.
Proof. intros Le H;rewrite(QrN.sub_value a b Le)in H;lia. Qed.
Ltac shorten:=match goal with E:(if asm.word_cmp Equal ?l(n2w 0)then _ else _)=n2w 0,K:?k<=count_steps(YiW _ 0(w2n ?n)) |- _=>apply YlBb in E;assert(k<=count_steps(w2n l))by(refine(YlBY _ l n k _ K);apply(YlBZ l n E);repeat match goal with G:(if asm.word_cmp Lower _ _ then _ else _)=n2w 0|- _=>apply YlBa in G end;first[assumption|eapply YlBc;eassumption])end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Section Slices.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma item_lookup:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
  End Slices.
Definition YlBd:N:=Eval vm_compute in YlBW(2952790016-2701132496).
Print YlBd.
End QdYa.
Module QdYb.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ Qay QbM QT QN Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr Qr9 QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat.
    Definition YdqG(live:word 64->Prop)(v:word 64):Prop:=YfX live(v-n2w 1)%w.
    Section Read.
Context {F:Type}.
Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Local Abbreviation work:=(@QbT.Ybq F).
    End Read.
End QdYb.
Module QdYc.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QA0 Qjl QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX.
  Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Definition storage_tail:prog 64:=ltac:(let b:=eval cbv[Yh guestFn_ws_get_storage body]in(Yh guestFn_ws_get_storage)in match b with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ ?t)))=>exact t end).
Section Tail.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma flat_if s g p q a:(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work s p a) ->(forall w,eval s g=Some(ValWord w) ->w=n2w 0 ->work s q a) ->work s(If g p q) (YA(If g p q)+a).
Proof.
intros P Q r t k E good W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:G;[|injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct v as[[w]|x|x y];try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite<-?YaO in W.
- apply bool_decide_spec in Z;destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q w eq_refl Z _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
- assert(Nz:w<>n2w 0)by(intros ->;rewrite bool_decide_eq_true_2 in Z by reflexivity;discriminate Z).
destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl Nz _ _ _ E good J)as H;apply N.add_le_mono_l;exact H.
Qed.
Lemma YlBe s:work s panLang.Skip 1.
Proof. intros r t k _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate. Qed.
  Lemma guard_off s u g q:(forall t,evaluate(q,s)<>(None,t)) ->evaluate(If g q panLang.Skip,s)=(None,u) ->u=s/\exists w,eval s g=Some(ValWord w) /\w=n2w 0.
Proof.
intros Out;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[v|];[|intros B;discriminate B].
destruct v as[[w]|x|x y];try(intros B;discriminate B);destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb].
- rewrite evaluate_eqn;cbn[evaluate_body];intros B;injection B as<-;split;[reflexivity|exists w;split;[reflexivity|apply bool_decide_spec in Z;exact Z]].
- intro B;exfalso;exact(Out u B).
Qed.
Definition YlBf:N:=Eval vm_compute in sharp_steps 32.
Definition tail_price:N:=Eval vm_compute in look_price+YlBf+YlBd+10000.
End Tail.
Print tail_price.
End QdYc.
Module QdYd.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX.
  Local Abbreviation lookb:=(Yh guestFn_trie_lookup).
Import QdYc.
  Definition walkb0:prog 64:=Yh guestFn_trie_walk.
Definition YlBg:prog 64:=match walkb0 with Dec _ _ _(Seq w _)=>w|_=>panLang.Skip end.
Definition YlBh:prog 64:=match YlBg with While _ b=>b|_=>panLang.Skip end.
Definition no_leaf:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Local Opaque evaluate Yi guestAst source_work YlBh.
Local Abbreviation lookz:=(Yh guestFn_trie_lookup).
Lemma YOP {F} (s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->@QbT.Ybq F(set_var key v s)q n) -> @QbT.Ybq F s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
rewrite<-?YaO in W;change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(bool_decide _)eqn:Bs;cbn beta iota in W;[|injection W as<-;lia].
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J);lia.
Qed.
Definition YlBi:N:=Eval vm_compute in YlBG+300.
Definition YlBj:N:=Eval vm_compute in YlBi+YlBf+10000.
Print YlBj.
End QdYd.
Module QdYe.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qa8 Qbx Qds QeC Qv8 Qhc Qfo QmY Qkw QmX QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qj4 Qds Qa8 QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx Qa8 QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
Import Q9R QdYa Qat QdYb QbX QdYc QdYd Qj4 Qk9.
  Local Abbreviation work:=(@QbT.Ybq _).
Local Abbreviation readb:=(Yh guestFn_buffer_read).
Local Abbreviation pushb:=(Yh guestFn_stack_push).
Lemma seq_none {F} (s u:state 64 F)p q:evaluate(Seq p q,s)=(None,u) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]m];[discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma if_none {F} (s u:state 64 F)g p q:evaluate(If g p q,s)=(None,u) ->exists w,eval s g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then p else q),s)=(None,u).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma YlBk {F} (s u:state 64 F)x e:evaluate(Assign Local x e,s)=(None,u) ->exists v,eval s e=Some v/\u=set_var x v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-;exists v;split;reflexivity|discriminate E].
Qed.
Lemma skip_none {F} (s u:state 64 F):evaluate(panLang.Skip,s)=(None,u) ->u=s.
Proof. intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;congruence. Qed.
Lemma YlBl {F} (s:state 64 F)p n:mapped s ->(match Yda Ytj p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q r t k E Nt W;destruct(Yda Ytj p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
exact(N.le_trans _ _ _(YdY _ Ywd _ _ P s _ _ _ M E Nt W)Q).
Qed.
Lemma keep {F} (s:state 64 F)x y v w:x<>y ->Ya s x w ->Ya(set_var y v s)x w.
Proof. intros N H;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[congruence|exact H]. Qed.
Lemma put {F} (s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Q];[reflexivity|congruence]. Qed.
Lemma copy_known:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlBm:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma short_scan base rate n b:n<=b ->Qj4.scan_steps base rate n<=base+rate*(b/8+7).
Proof.
intro L;unfold Qj4.scan_steps;pose proof(N.Div0.div_le_mono n b 8 L);pose proof(N.mod_lt n 8 ltac:(discriminate)).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma copy_at {F} (s:state 64 F)a b c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memcpy") [a;b;c]body ls rt ->work(set_locals ls(dec_clock s))body(38+96*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va vb,extra.OPT_MMAP(eval s) [a;b;c]=Some[va;vb;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a),(eval s b);try discriminate Args;do 2 eexists;reflexivity. }
destruct A2 as(va&vb&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)copy_known A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwW _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 38 96 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
Lemma zero_at {F} (s:state 64 F)a c w lim body ls rt:mapped s ->eval s c=Some(ValWord w) ->w2n w<=lim ->lim<=1000000 ->QJ.entry_call s(strlit "memzero") [a;c]body ls rt ->work(set_locals ls(dec_clock s))body(36+65*(lim/8+7)).
Proof.
intros M C L Lim En;pose proof En as(vs&Args&_).
assert(A2:exists va,extra.OPT_MMAP(eval s) [a;c]=Some[va;ValWord w]).
{ cbn[extra.OPT_MMAP]in Args|- *;rewrite C in Args|- *;destruct(eval s a);try discriminate Args;eexists;reflexivity. }
destruct A2 as(va&A2).
destruct(entered s _ _ body ls rt _ _ _ _(proj1 M)YlBm A2 En)as(-> & ->).
refine(work_most _ _ _ _(YhwX _ w(M:mapped(set_locals _(dec_clock s)))_ _) (short_scan 36 65 _ _ L)).
- unfold Ya;cbn[set_locals locals];first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- change wrap with 18446744073709551616;lia.
Qed.
  Definition YlBn:exp 64:=Cmp Lower(Var Local(strlit "start")) (Var Local(strlit "buf_len")).
Definition YlBo:prog 64:=Assign Local(strlit "avail") (Op Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition YlBp:prog 64:=If(Cmp Lower(Var Local(strlit "size")) (Var Local(strlit "avail"))) (Assign Local(strlit "avail") (Var Local(strlit "size")))panLang.Skip.
Definition YlBq:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "out");Op Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition YlBr:prog 64:=panLang.Call(Some(None,None)) (strlit "memzero") [Op Add[Var Local(strlit "out");Var Local(strlit "avail")];Op Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Lemma read_shape:readb=Dec(strlit "avail")One(panLang.Const(n2w 0)) (Seq(If YlBn(Seq YlBo(Seq YlBp YlBq))panLang.Skip) (Seq YlBr(panLang.Return(panLang.Const(n2w 0))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlBs {F} (s u:state 64 F)sz a:Ya s(strlit "size")sz ->Ya s(strlit "avail")a ->evaluate(YlBp,s)=(None,u) ->Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz.
Proof.
intros Sz Av E;destruct(if_none _ _ _ _ _ E)as(w&G&E2).
assert(G2:w=if word_lo sz a then n2w 1 else n2w 0).
{ cbn[eval lookup_kvar]in G;unfold Ya in Sz,Av;rewrite Sz,Av in G;cbn[ValWord word_cmp]in G;destruct(word_lo sz a);injection G as<-;reflexivity. }
rewrite word_lo_w2n in G2;destruct(w2n sz<?w2n a)eqn:C;subst w.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E2;cbn iota in E2.
destruct(YlBk _ _ _ _ E2)as(v&V& ->);cbn[eval lookup_kvar]in V;unfold Ya in Sz;rewrite Sz in V;injection V as<-.
split;[apply keep;[discriminate|exact Sz]|exists sz;split;[apply put|apply N.le_refl]].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E2;cbn iota in E2;rewrite(skip_none _ _ E2).
split;[exact Sz|exists a;split;[exact Av|apply N.ltb_ge in C;exact C]].
Qed.
Lemma YlBt {F} (s u:state 64 F)f args x w:evaluate(panLang.Call(Some(None,None))f args,s)=(None,u) ->Ya s x w ->Ya u x w.
Proof. intros E H;destruct(Qjy.call_none _ _ _ _ E)as(_&_&_&_&y&_&_&Back);unfold Ya;rewrite Back;exact H. Qed.
Lemma YlBu {F} (s u:state 64 F):evaluate(YlBo,s)=(None,u) ->exists a,u=set_var(strlit "avail") (ValWord a)s.
Proof.
intro E;destruct(YlBk _ _ _ _ E)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V.
cbn[lookup_kvar]in V;destruct(FLOOKUP(locals s)(strlit "buf_len"))as[[[a]| |]|],(FLOOKUP(locals s)(strlit "start"))as[[[b]| |]|];try discriminate V;cbn in V;injection V as<-;eexists;reflexivity.
Qed.
Definition short_read:N:=Eval vm_compute in 2000+(38+96*(32/8+7))+(36+65*(32/8+7)).
Theorem YlBv {F} (s:state 64 F)sz:mapped s ->Ya s(strlit "size")sz ->w2n sz<=32 ->work s readb short_read.
Proof.
intros M Sz Le;rewrite read_shape.
refine(work_most s _ _ _(YOP s _ _ _ _(1+((300+(38+96*(32/8+7)))+(1+((200+(36+65*(32/8+7)))+100))))_)_);[|vm_compute;discriminate].
intros v V;cbn[eval]in V;injection V as<-;set(s1:=set_var _ _ s).
assert(M1:mapped s1)by exact M.
assert(S1:Ya s1(strlit "size")sz)by(apply keep;[discriminate|exact Sz]).
assert(A1:Ya s1(strlit "avail") (n2w 0))by apply put.
clearbody s1.
apply flat_seq.
- refine(work_most s1 _ _ _(flat_if s1 _ _ _(200+(38+96*(32/8+7)))_ _)_);[| |vm_compute;discriminate].
+intros w _ _.
refine(work_most s1 _ _ _(flat_seq s1 _ _ 50(81+(38+96*(32/8+7))) (YlBl s1 _ _ M1 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros m Em;pose proof(YI _ _ _ _ Em M1)as Mm;destruct(YlBu _ _ Em)as(a&Q).
assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put);clear Q Em.
refine(work_most m _ _ _(flat_seq m _ _ 50(30+(38+96*(32/8+7))) (YlBl m _ _ Mm _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu Mm)as Mu;destruct(YlBs _ _ sz a Sm Am Eu)as(_&b&Ab&Lb).
refine(work_most u _ _ _(flat_call u _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros body ls rt En;exact(copy_at u _ _(Var Local(strlit "avail"))b 32 body ls rt Mu Ab(N.le_trans _ _ _ Lb Le)ltac:(discriminate)En).
+intros w _ _;refine(work_most _ _ _ _(YlBe _)_);vm_compute;discriminate.
- intros u Eu;pose proof(YI _ _ _ _ Eu M1)as Mu.
assert(St:Ya u(strlit "size")sz/\exists b,Ya u(strlit "avail")b/\w2n b<=w2n sz).
{ destruct(if_none _ _ _ _ _ Eu)as(w&_&E2);destruct(negb _)in E2.
- destruct(seq_none _ _ _ _ E2)as(m&E3&E4);destruct(seq_none _ _ _ _ E4)as(m2&E5&E6).
destruct(YlBu _ _ E3)as(a&Q);assert(Sm:Ya m(strlit "size")sz)by(rewrite Q;apply keep;[discriminate|exact S1]).
assert(Am:Ya m(strlit "avail")a)by(rewrite Q;apply put).
destruct(YlBs _ _ sz a Sm Am E5)as(S2&b&A2&L2).
split;[exact(YlBt _ _ _ _ _ _ E6 S2)|exists b;split;[exact(YlBt _ _ _ _ _ _ E6 A2)|exact L2]].
- rewrite(skip_none _ _ E2);split;[exact S1|exists(n2w 0);split;[exact A1|apply N.le_0_l]]. }
destruct St as(Su&b&Ab&Lb).
assert(Arg:eval u(Op Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-b)%w)).
{ unfold Ya in Su,Ab;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Su,Ab;reflexivity. }
assert(Small:w2n(sz-b)%w<=32).
{ assert(Q:w2n(sz-b)%w=w2n sz-w2n b)by(apply word_sub_w2n;apply WORD_LS;exact Lb);rewrite Q;lia. }
refine(work_most u _ _ _(flat_seq u _ _ _ 100(flat_call u _ _ _(36+65*(32/8+7)) (or_intror eq_refl)_) (fun x _=>_))_);[| |vm_compute;discriminate].
{ intros body ls rt En;exact(zero_at u _ _ _ 32 body ls rt Mu Arg Small ltac:(discriminate)En). }
refine(work_most _ _ _ _(flat_return _ _)_);vm_compute;discriminate.
Qed.
Print short_read.
  Definition YlBw k:exp 64:=panLang.Load panLang.One(Op Add[Var Global(strlit "ev");panLang.Const(n2w k)]).
Definition YlBx:prog 64:=panLang.Call(Some(None,None)) (strlit "memcpy") [Var Local(strlit "ns");YlBw 8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YlBy:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq(If _ g _)_))=>g|_=>panLang.Skip end.
Definition YlBz:prog 64:=match pushb with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition push_full:prog 64:=match YlBy with Seq a _=>a|_=>panLang.Skip end.
Definition YlC0:prog 64:=match YlBy with Seq _(Dec _ _ _(Seq a _))=>a|_=>panLang.Skip end.
Definition YlC1:prog 64:=match YlBy with Seq _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YlC2:exp 64:=Cmp NotLower(Var Local(strlit "sp")) (Var Local(strlit "cap")).
Lemma push_shape:pushb=Dec(strlit "sp")One(YlBw 16) (Dec(strlit "cap")One(YlBw 232) (Seq(If YlC2 YlBy panLang.Skip)YlBz)).
Proof. vm_compute;reflexivity. Qed.
Lemma grow_shape:YlBy=Seq push_full(Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq YlC0(DecCall(strlit "ns")One(strlit "scratch_alloc") [Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] (Seq YlBx YlC1)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlC3:exists g e,YlC0=If g(Assign Local(strlit "ncap")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma Yksl:exists g e,push_full=If g(Raise(strlit "EvmErr")e)panLang.Skip.
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Lemma YlC4 {F} (s u:state 64 F)t e:evaluate(Raise t e,s)=(None,u) ->False.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E.
Qed.
Definition alloc_fee:N:=Eval vm_compute in match YaI(YkVV YkXx) (strlit "scratch_alloc")with Some n=>n|None=>0 end.
Print alloc_fee.
Lemma YlC5 {F} (s:state 64 F)args body ls rt:mapped s ->QJ.entry_call s(strlit "scratch_alloc")args body ls rt ->work(set_locals ls(dec_clock s))body alloc_fee.
Proof.
intros M(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi(strlit "scratch_alloc"))as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine(YHQ _ ps b sh alloc_fee D _(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W);vm_compute;reflexivity.
Qed.
Definition push_fee:N:=Eval vm_compute in 2000+alloc_fee+(38+96*(32768/8+7)).
Print push_fee.
Theorem YlC6 {F} (s:state 64 F)h:mapped s ->eval s(YlBw 16)=Some(ValWord h) ->w2n h<=1024 ->work s pushb push_fee.
Proof.
intros M Hh Le;rewrite push_shape.
refine(work_most s _ _ _(YOP s _ _ _ _(100+(alloc_fee+(38+96*(32768/8+7))+1500))_)_);[|vm_compute;discriminate].
intros v V;rewrite Hh in V;injection V as<-.
assert(P1:Ya(set_var(strlit "sp") (ValWord h)s) (strlit "sp")h)by apply put.
assert(M1:mapped(set_var(strlit "sp") (ValWord h)s))by exact M.
set(s1:=set_var _ _ s)in*;clearbody s1;clear Hh M s.
refine(work_most s1 _ _ _(YOP s1 _ _ _ _(alloc_fee+(38+96*(32768/8+7))+1500)_)_);[|vm_compute;discriminate].
intros v V;clear V.
assert(P2:Ya(set_var(strlit "cap")v s1) (strlit "sp")h)by(apply keep;[discriminate|exact P1]).
assert(M2:mapped(set_var(strlit "cap")v s1))by exact M1.
set(s2:=set_var _ _ s1)in*;clearbody s2;clear P1 M1 s1.
refine(work_most s2 _ _ _(flat_seq s2 _ _(alloc_fee+(38+96*(32768/8+7))+1200)200(work_most s2 _ _ _(flat_if s2 _ _ _(alloc_fee+(38+96*(32768/8+7))+1100)_ _)_) (fun u Eu=>YlBl u _ _(YI _ _ _ _ Eu M2)_))_); [| |vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
2:{ intros w _ _;refine(work_most _ _ _ _(YlBe _)_);vm_compute;discriminate. }
intros w _ _;rewrite grow_shape.
refine(work_most s2 _ _ _(flat_seq s2 _ _ 100(alloc_fee+(38+96*(32768/8+7))+900) (YlBl s2 _ _ M2 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;assert(u=s2)as ->.
{ destruct Yksl as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2;[destruct(YlC4 _ _ _ _ E2)|exact(skip_none _ _ E2)]. }
clear Eu.
refine(work_most s2 _ _ _(YOP s2 _ _ _ _(alloc_fee+(38+96*(32768/8+7))+800)_)_);[|vm_compute;discriminate].
intros v2 _.
assert(P3:Ya(set_var(strlit "ncap")v2 s2) (strlit "sp")h)by(apply keep;[discriminate|exact P2]).
assert(M3:mapped(set_var(strlit "ncap")v2 s2))by exact M2.
set(s3:=set_var _ _ s2)in*;clearbody s3;clear P2 M2 s2.
refine(work_most s3 _ _ _(flat_seq s3 _ _ 100(alloc_fee+(38+96*(32768/8+7))+600) (YlBl s3 _ _ M3 _)_)_);[vm_compute;reflexivity| |vm_compute;discriminate].
intros u Eu;pose proof(YI _ _ _ _ Eu M3)as M4.
assert(P4:Ya u(strlit "sp")h).
{ destruct YlC3 as(g&e&Q);rewrite Q in Eu;destruct(if_none _ _ _ _ _ Eu)as(b&_&E2);destruct(negb _)in E2.
- destruct(YlBk _ _ _ _ E2)as(v3&_& ->);apply keep;[discriminate|exact P3].
- rewrite(skip_none _ _ E2);exact P3. }
clear Eu P3 M3 s3.
refine(work_most u _ _ _(flat_bind u _ _ _ _ _ alloc_fee((38+96*(32768/8+7))+500) (fun body ls rt En=>YlC5 u _ body ls rt M4 En)_)_);[|vm_compute;discriminate].
intros body ls rt v3 z _ Run.
assert(P5:Ya(set_var(strlit "ns")v3(set_locals(locals u)z)) (strlit "sp")h)by(apply keep;[discriminate|exact P4]).
assert(M5:mapped(set_var(strlit "ns")v3(set_locals(locals u)z)))by exact(YI _ _ _ _ Run M4).
set(s6:=set_var _ _ _)in*;clearbody s6;clear Run P4 M4 z u.
assert(Arg:eval s6(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(h*n2w 32)%w)).
{ unfold Ya in P5;cbn[eval extra.OPT_MMAP lookup_kvar];rewrite P5;reflexivity. }
assert(Small:w2n(h*n2w 32)%w<=32768).
{ rewrite<-(n2w_w2n h),word_mul_n2w,w2n_n2w;refine(N.le_trans _ _ _(N.Div0.mod_le _ _)_);lia. }
refine(work_most s6 _ _ _(flat_seq s6 _ _(100+(38+96*(32768/8+7)))200(work_most s6 _ _ _(flat_call s6 _ _ _(38+96*(32768/8+7)) (or_intror eq_refl)_)_) (fun x Ex=>YlBl x _ _(YI _ _ _ _ Ex M5)_))_); [|vm_compute;discriminate|vm_compute;reflexivity|vm_compute;discriminate].
intros b1 l1 r1 En;exact(copy_at s6 _ _ _ _ 32768 b1 l1 r1 M5 Arg Small ltac:(discriminate)En).
Qed.
Example floors:Qcg.floor_ok readb=true/\Qcg.floor_ok pushb=true.
Proof. vm_compute;split;reflexivity. Qed.
End QdYe.
Module QdYf.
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
Import Qbn Qao QN QT QQ Qa8 QbT Qay.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Section Reference.
Context {F:Type}.
Variable prices:mlstring->option N.
Hypothesis Env:@Ydq F prices.
Hypothesis Hashed:prices(strlit "node_hash_cached")=Some 3322741437916.
Hypothesis Fail:prices(strlit "mpt_fail")=Some 5.
Lemma body_at(s:state 64 F)f args body ls rt n:mapped s ->prices f=Some n ->QJ.entry_call s f args body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body n.
Proof.
intros M H(vs&_&L&_)r t k E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L].
destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
exact(Env _ ps b sh n D H(set_locals _(dec_clock s))r t k(M:mapped(set_locals _(dec_clock s)))E Nt W).
Qed.
Lemma short(s:state 64 F)a b c w:mapped s ->eval s c=Some(ValWord w) ->w2n w<=32 ->YA(Call(Some(None,None))(strlit "memcpy")[a;b;c])<=100 ->QbT.Ybq s(Call(Some(None,None))(strlit "memcpy")[a;b;c])1200.
Proof.
intros M C L S.
refine(Q9R.work_most s _ _ _(QJe.flat_call s _ _ _(38+96*(32/8+7)) (or_intror eq_refl)_)_).
- intros body ls rt En;exact(QdYe.copy_at s a b c w 32 body ls rt M C L ltac:(discriminate)En).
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
Local Ltac quiet M:=apply QdYe.YlBl; [exact M|vm_compute;reflexivity].
Local Ltac chain s M a b:=refine(Q9R.work_most s _ _ _(QJe.flat_seq s _ _ a b _ _)_); [|let u:=fresh "u" in let E:=fresh "E" in intros u E;pose proof(YI _ _ _ _ E M)as MapNext|vm_compute;discriminate].
Local Ltac choose s n:=refine(Q9R.work_most s _ _ _(QdYc.flat_if s _ _ _ n _ _)_); [intros w G Z|intros|vm_compute;discriminate].
Local Ltac copy32 s M:=refine(Q9R.work_most s _ _ _(QJe.flat_seq s _ _ 1200 30 _ _)_); [refine(short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate|intros y Y;quiet(YI _ _ _ _ Y M)|vm_compute;discriminate].
Theorem YlC7: @Yb1 F YA(Yh guestFn_node_write_ref)3322741447916.
Proof.
intros s r t k M E Nt W.
enough(A:QbT.Ybq s(Yh guestFn_node_write_ref)3322741447916)by exact(A r t k E Nt W).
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
refine(Q9R.work_most _ _ _ _(QJe.flat_call u0 _ _ _ 5(or_intror eq_refl)_)_); [intros;eapply body_at; [eassumption|first[exact Fail|exact Hashed]|eassumption]|vm_compute;discriminate].
+rename MapNext into M3.
refine(Q9R.work_most u1 _ _ _(QdYd.YOP u1 _ _ _ _ 3322741445700 _)_);[|vm_compute;discriminate].
intros rp R;refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _ 3322741445600 _)_);[|vm_compute;discriminate].
intros rl L.
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M3.
chain entry Me 1500 3322741444000.
*choose entry 1400;[|quiet Me].
destruct(small entry w G Z)as(n&N&Bound).
chain entry Me 1200 100;[refine(short entry _ _ _ n Me N Bound _);vm_compute;discriminate|quiet MapNext].
*rename MapNext into M4.
refine(Q9R.work_most _ _ _ _(QJe.flat_bind u2 _ _ _ _ _ 3322741437916 2000 _ _)_);[| |vm_compute;discriminate].
-- intros;eapply body_at; [eassumption|first[exact Fail|exact Hashed]|eassumption].
-- intros p ls rt v z En Run.
match goal with|-QbT.Ybq ?st _ _=>set(last:=st)end.
assert(Ml:mapped last)by exact(YI _ _ _ _ Run M4).
chain last Ml 100 1500;[quiet Ml|].
copy32 u3 MapNext.
Qed.
End Reference.
End QdYf.
Module QdYg.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import alist.
Import QJ QgM Qaf Qjb Qbn Qrh QQ Qao QoO QoR QbM Qbx Qa8 Qms Qcn Qfl QdKF Qwb QdKK QdKL Qo6 QeC Qpk.
Open Scope N_scope.
Import Qwh.
Import QdYP QdYf.
Definition ref_price:N:=3322741447916.
Lemma YlC8 F:@Yb1 F YA(Yh guestFn_node_write_ref)ref_price.
Proof.
refine(YlC7 _(YlAq F)_ _);vm_compute;reflexivity.
Qed.
Definition short_table:=YMX|+ (strlit "node_write_ref",ref_price).
Lemma short_table_sound F:@Ydq F(YaI short_table).
Proof.
exact(YlX _ _ _ _ _ _(YlAq F)YlAr(YlC8 F)).
Qed.
Definition finish_price:N:=Eval vm_compute in match cell_body short_table(Yh guestFn__node_rlp_finish)with Some n=>n|None=>0 end.
Definition walk_row:N:=Eval vm_compute in match cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhW with Some n=>n|None=>0 end.
Print finish_price.
Print walk_row.
Lemma walk_checked:cell_body short_table(Yh guestFn__node_rlp_finish)=Some finish_price/\cell_body(short_table|+ (strlit "_node_rlp_finish",finish_price))YhW=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque short_table sharp_rows.
Theorem walk_row_work F:@Yb1 F YA YhW walk_row.
Proof.
destruct walk_checked as(A&B);refine(Ykaf F _ _ _ _ B).
exact(YlX _ _ _ _ _ _(short_table_sound F)finish_decl(Ykaf F _ _ _(short_table_sound F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbGH.
Theorem sharp_walk_work {F} root(start:state 64 F):YbGL root start ->YbZ root start(While Yig YhW)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While Yig YhW)st/\mapped st/\ ((~Yb0q Yig st/\j=0) \/exists ptr chain,YkH st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames); [|unfold fill_loop_price;pose proof(YbGI _ _ _ Layout);nia].
eapply(Yos YA Yig YhW inv walk_row); [|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0q Yig st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbGI _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1l YhW eq_refl F _ _ Body).
- assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YI _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0q Yig u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbGK;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some((4+walk_row)*YbGH))(over[])(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbGH))(over[])(Yh guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbGH.
Theorem fill_covered:YjL(Yh guestFn__node_rlp_fill)fill_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ykah Ykag));intros input ctxt s0 k(Env&Size).
refine(YUL _ _ _ _ Env _ _ _ fill_checked).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
End QdYg.
Module QdYh.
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
Import QN Qay QT QJ Qj2 QdYQ QdYP Qbx.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition hash_rate:N:=110000000000.
Definition nothing(_:mlstring):option N:=None.
Definition hash_code:=Yh guestFn_node_hash_cached.
Definition hash_fee:N:=Eval vm_compute in match heap_quote hash_rate(YaI YMX)no_marks nothing hash_code with Some n=>n|None=>0 end.
Print hash_fee.
Lemma YlC9:heap_quote hash_rate(YaI YMX)no_marks nothing hash_code=Some hash_fee.
Proof. vm_compute;reflexivity. Qed.
Theorem hash_paid {F} root(start:state 64 F):paid hash_rate root start hash_code hash_fee.
Proof.
assert(Env:Yhi root start(YaI YMX)).
{ intros f ps b sh n D P;apply Ydr;exact(YlAq F _ _ _ _ _ D P). }
refine(quote_marks hash_rate root start _ Env no_marks nothing _ _ _ _ YlC9).
- intros;discriminate.
- intros q m I;vm_compute in I;contradiction.
Qed.
End QdYh.
Module QdYi.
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
Import QN QQ Qay QT QJ QkT QdYQ QdYP Qbx.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYf QdYh.
Definition YlCA(p:prog 64):option N:=match p with|If(Cmp Lower _ _)_ _=>Some 1500|Call _ f _=>if bool_decide(f=strlit "memcpy")then Some 1200 else None|_=>None end.
Definition YlCB f:=if bool_decide(f=strlit "memcpy")then None else YaI YMX f.
Definition hash_only f:=if bool_decide(f=strlit "node_hash_cached")then Some hash_fee else None.
Definition ref_body:=Yh guestFn_node_write_ref.
Definition YlCC:N:=Eval vm_compute in match heap_quote hash_rate YlCB YlCA hash_only ref_body with Some n=>n|None=>0 end.
Print YlCC.
Lemma YlCD:heap_quote hash_rate YlCB YlCA hash_only ref_body=Some YlCC.
Proof. vm_compute;reflexivity. Qed.
Lemma YlCE:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(hash_code,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlCF:list(prog 64*N):= [(Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "dst");panLang.Const(n2w 1)];panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 24)]);panLang.Const(n2w 32)],1200); (If(Cmp Lower(Var Local(strlit "rl")) (panLang.Const(n2w 32))) (Seq(Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "dst");Var Local(strlit "rp");Var Local(strlit "rl")]) (panLang.Return(Var Local(strlit "rl"))))panLang.Skip,1500); (Call(Some(None,None))(strlit "memcpy")[Op asm.Add[Var Local(strlit "dst");panLang.Const(n2w 1)];Var Local(strlit "h");panLang.Const(n2w 32)],1200)].
Lemma YlCG:marked_regions YlCA ref_body=YlCF.
Proof. vm_compute;reflexivity. Qed.
Theorem YlCH {F} root(start:state 64 F):paid hash_rate root start ref_body YlCC.
Proof.
assert(Env:Yhi root start YlCB).
{ intros f ps b sh n D P;unfold YlCB in P;destruct(bool_decide _)in P;[discriminate|].
apply Ydr;exact(YlAq F _ _ _ _ _ D P). }
refine(quote_marks hash_rate root start _ Env YlCA hash_only _ _ _ _ YlCD).
- intros f ps p sh n s D B R M;unfold hash_only in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite YlCE in D;injection D as _<- _.
exact(hash_paid root start s R M).
- intros q m I;rewrite YlCG in I;unfold YlCF in I.
destruct I as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-;intros s R M; (refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)_ M _);[vm_compute;reflexivity|]).
all:try solve[refine(short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate].
refine(Q9R.work_most s _ _ _(QdYc.flat_if s _ _ _ 1400 _ _)_);[|intros;apply QdYe.YlBl;[exact M|vm_compute;reflexivity]|vm_compute;discriminate].
intros w G Z;destruct(small s w G Z)as(n&N&Bound).
refine(Q9R.work_most s _ _ _(QJe.flat_seq s _ _ 1200 100 _ _)_).
+refine(short s _ _ _ n M N Bound _);vm_compute;discriminate.
+intros t E;apply QdYe.YlBl;[exact(YI _ _ _ _ E M)|vm_compute;reflexivity].
+vm_compute;discriminate.
Qed.
End QdYi.
Module QdYj.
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
Import QN QQ Qay QT QJ QkT Qj2 QdYQ QdYP Qbx.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYh QdYi Qlm QdKK.
Definition finish_code:=Yh guestFn__node_rlp_finish.
Definition YlCI(p:prog 64):option N:=match p with|Dec i _ _ _=>if(bool_decide(i=strlit "j") ||bool_decide(i=strlit "i"))%bool then Some 0 else None|_=>None end.
Definition item i:=fst(List.nth i(marked_regions YlCI finish_code) (panLang.Skip,0)).
Definition reading:=item 0%nat.
Definition writing:=item 1%nat.
Definition YkN1:=match writing with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition row:=loop_part YkN1.
Definition ending:=match YkN1 with Seq _ q=>q|_=>panLang.Skip end.
Definition stop:exp 64:=panLang.Const(n2w 16).
Definition write_guard:=below(strlit "j")stop.
Lemma YlCJ:writing=Dec(strlit "j")One(panLang.Const(n2w 0))(Seq(While write_guard row)ending).
Proof. vm_compute;reflexivity. Qed.
Definition reference f:=if bool_decide(f=strlit "node_write_ref")then Some YlCC else None.
Definition quote p:=heap_quote hash_rate(YaI YMX)no_marks reference p.
Definition price_of p:=match quote p with Some m=>m|None=>0 end.
Definition row_fee:=Eval vm_compute in price_of row.
Definition YlCK:=Eval vm_compute in price_of ending.
Definition YlCL:=Eval vm_compute in YTW(panLang.Const(n2w 0)) (1+(scan_cost write_guard row row_fee 16+YlCK)).
Definition read_fee:=Eval vm_compute in match cell_body YMX reading with Some n=>n|None=>0 end.
Definition ranges(p:prog 64):option N:=match p with|Dec i _ _ _=>if bool_decide(i=strlit "j")then Some YlCL else if bool_decide(i=strlit "i")then Some read_fee else None|_=>None end.
Definition YlCM:=Eval vm_compute in match heap_quote hash_rate(YaI YMX)ranges reference finish_code with Some n=>n|None=>0 end.
Eval vm_compute in(row_fee,YlCK,read_fee,YlCL,YlCM).
Lemma prices_ok:quote row=Some row_fee/\quote ending=Some YlCK/\ cell_body YMX reading=Some read_fee/\heap_quote hash_rate(YaI YMX)ranges reference finish_code=Some YlCM/\ marked_regions ranges finish_code=[(reading,read_fee);(writing,YlCL)] /\framed_stride(strlit "j")row=Some 1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlCN:paid hash_rate root start row row_fee ->paid hash_rate root start ending YlCK ->paid hash_rate root start writing YlCL.
Proof.
intros Row Last s R M;rewrite YlCJ in R|-*;change YlCL with(YTW(panLang.Const(n2w 0)) (1+(scan_cost write_guard row row_fee 16+YlCK)));apply pays_dec;intros v Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[eval]in Z;injection Z as<-.
apply pays_seq.
- pose proof prices_ok as(_&_&_&_&_&Step).
refine(counted_pays hash_rate root start _(strlit "j")stop row(n2w 16)row_fee 16 Step _ _ _ Step Row _ _ _ _ _).
+vm_compute;reflexivity.
+intros;reflexivity.
+intros;reflexivity.
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YDK.
+reflexivity.
+exact(N.le_refl 16).
- intros u Run;exact(Last u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
End Cost.
End QdYj.
Module QdYk.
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
Import QU QT QbT Qao QQ QN QbA QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qbq Qhj Qem Qzm QkT Qlm Qm0 QbT.
Local Opaque root_lookup.
Import Qj2 Qet Qc6 Qcw QbH Qce Qav Qe3 Qfd QJ QeQ Qao Qbq Qg2 QaP Qbt QkT Qad Qax Qf6 Qlm Qm0.
Local Opaque root_lookup.
  Definition depth:N:=8000000.
    Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma lift_mono a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(YoG(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->Ybq s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=YoG gs<=n.
Lemma fits_other n gs key v:YaD1 Global key=true ->fits n gs ->fits n(gs|+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,YoG;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YtF(fits n)F allow) ->arena_check allow p=true ->mapped s ->Ybq s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,lift_mono;exact(Yqo(fits(YoG(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as<-;injection E as<- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with|-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->pays s(If e p q) (YA(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;unfold left;lia].
rewrite<-?YaO in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- apply bool_decide_spec in Z;subst w;destruct(Yaz YA q s)as[j J];rewrite J in W;injection W as<-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(Yaz YA p s)as[j J];rewrite J in W;injection W as<-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
  Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->pays s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left];repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_call f args(s:state 64 F)a: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->pays s(panLang.Call(Some(None,None))f args) (YA(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;nia].
injection W as<-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as<- <-;cbn[left]in*;repeat match goal with|-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma pays_body_bind key sh f args q(s:state 64 F)a b: (forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->mapped s ->pays s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left]in*;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left]in*;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as<- <-;specialize(P good H).
match goal with|-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as<-;nia.
Qed.
  Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->pays(dec_clock s)body price/\ match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end):forall n s,inv s n ->pays s(While g body) (YA(While g body)+(YA(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;injection E as<- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(Yaz YA body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[left]in Pd;try solve[injection W as<-;injection E as<- <-;cbn[left];nia].
all:destruct next as(m&smaller&next);destruct(Yaz YA(While g body)u)as[h H];pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as<-;nia.
Qed.
End Paid.
  Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(check_marks[]p)(andb(Yg8 p)(excludes_site Ynb Yno p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in*.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/YoG(globals s)=1+w2n Yy).
{ unfold YoG;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp&H&Le)|Full].
- destruct(Yie p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq&Hq&Lo&Hi).
unfold YoG in*;rewrite H in Fit;rewrite Hq;cbn[ValWord]in*.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(Yb6x(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YtF(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w& -> &_).
exact(N.le_trans _ _ _(proj1(Yb6y _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
  Definition below_heap {F} (s t:state 64 F):=YoG(globals t)<=YoG(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yqo(fits(YoG(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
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
intros C0 L E;unfold lookup_code in L;rewrite Yey in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(Yd8 _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold room,lift,YoG;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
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
destruct(Ypv _ _ _ _ Q)as(z&_&R).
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
pose proof(growing_env(YoG(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.
  Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:Yhi root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition alloc_bytes f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition paid_name f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with|Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(paid_name f))(has_set b) |Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b|panLang.Call _ f _=>paid_name f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with|Dec _ _ _ b=>Yix(YA p)(heap_quote b) |DecCall _ _ f args b=>match bodies f with Some u=>Yix(YA p)(Yn4(Some u)(heap_quote b))|None=>if grows f then Yix(YA p)(Yn4(callee f)(option_map(fun k=>k-C*alloc_bytes f args)(heap_quote b)))else None end|Seq a b=>Yix 1(Yn4(heap_quote a)(heap_quote b)) |If _ a b=>Yix(YA p)(YyZ N.max(heap_quote a)(heap_quote b)) |panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YA p)else None|None=>None end else match bodies f with Some u=>Some(YA p+u)|None=>None end|_=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body u.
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
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as<-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(YP2 root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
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
pose proof(YkLG st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(YasS _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite<-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YI _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End QdYk.
Module QdYl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Import panLang.
Import Qet Qa1 Qbt Qbq QQ QT QaC QJ QjB QaA.
Import Ast.
Import Q6y QqX QqD Qa7r.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT Qa1 QU QaM QJ QaC QQ Qbq.
Import Parameters SourceSemantics.
Import QjB Qad Qax ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX QbY Qbe Qr7 QaN Qa7y Qa7x Qa82 Q6y.
Import alignment.
Import Qa87 Qa7s QqX Qt6 Qrx Qfe QaQ Qbt Qpy QZH Qa8Z Qa88 Qar Qa8a Qa83 QU.
Import SourceSemantics.
Import QyY Qa8d Qa8g Qa8w Qa8o Qrx Qt6 QqX.
Import Qa8h Qo6 Qtf.
Import Qa7s Qa8L Qa8p Qa8N Qa8y Qa91 Qaf8 Qa8Q Qa8M Qa7x QqD Qa7r Q6y Qax Qet QdYk.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->Qg2.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply lift_mono in Le;unfold room;lia. Qed.
Lemma tail_grows:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail YbFY.
Lemma header_drops {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->evaluate(Y8t,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&A&L&Call&Run& ->).
cbn[extra.OPT_MMAP eval]in A;unfold YwJ in A;rewrite P in A;injection A as<-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ D L)as(w& [= <-] &Arg& ->).
destruct(YbFK(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h&H& ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(YoG(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;unfold fits in Le;apply lift_mono in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YI _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YbFZ in Run;pose proof(alloc_takes(strlit "buf")One YbFY buffer_tail entry u v(n2w h+n)%w tail_grows Mz(YbH8 entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcX s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma width_pos n f:1<=YnE n f.
Proof. unfold YnE;destruct(YbHg n f)eqn:B;[lia|]. pose proof(YbHf n);lia. Qed.
Lemma leaf_drops {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->Ypk s value vlen vf ->eval s(Yi3 48)=Some(ValWord value) ->eval s(Yi3 56)=Some(ValWord vlen) -> (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YnE clen cf+YnE vlen vf ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len&last&Rl&E& ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
pose proof(YbIU _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Branch&Header).
pose proof(YbIU _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(header_drops entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(width_pos clen cf);pose proof(width_pos vlen vf);lia.
Qed.
Lemma extension_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(YnE clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yi3 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y3P frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(Yok(w2n pad)136) -> (YUy child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=YnE clen cf+w2n(Y0F child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf&w&Rc&D& ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue&last&Rl&E& ->).
assert(Vp:pay=ValWord(n2w(YnE clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40(n2w(YnE clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(YnE clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
rewrite evaluate_eqn in Ext;cbn[YvS evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(YI9,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yi3 48)=eval s(Yi3 48))by(apply(YPN s entry node 48 Node Ne);reflexivity).
destruct(YbKY entry mid(YnE clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y2a entry child=Y0F child tag len)by(unfold Y2a,YbJh,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YI9=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybg key YI9 Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(after&Skip&Header).
rewrite evaluate_eqn in Skip;cbn[YvS evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(width_pos clen cf);lia) (YI _ _ _ _ Ext M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma branch_drops {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:let width:=YbJu child tag len in let sz:=YbJw width 0 16 in mapped s ->YaH s hp fp sp ->YbD hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+YnE vlen vf+9<dimword 64 ->eval s(Yi3 160)=Some(ValWord value) ->eval s(Yi3 168)=Some(ValWord vlen) ->Ypk s value vlen vf -> (forall m,holds frame m ->forall a,YbK7 node value vlen a ->m a=memory s a) ->Y3P frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJy frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(Yok(w2n pad)136) -> (forall i,i<16 ->YUy(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+YnE vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k&u&Read&A& ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay&v&Rp0&B& ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf&w&Rc&D0& ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen&last&Rl&E& ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t),entry)=(Some(panSem.Return ret),last))in E.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 2 YI9)eq_refl a b(Some(panSem.Return v))R)E)as(mid&Ext&Later).
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YwJ(n2w 0)).
{ unfold entry,Ya,YwJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
rewrite evaluate_eqn in Ext;cbn[YvS evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
destruct(YdO _ _ _ _ _(fun a b v R=>Ys8(YvS 3 YJG)eq_refl a b(Some(panSem.Return v))R)Later)as(mid&Scan&Header).
rewrite evaluate_eqn in Scan;cbn[YvS evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(YJG,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s entry node i Node Ne);reflexivity).
pose proof(YbKN entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKO entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")YJG eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybg(strlit "k")YJG eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Ypk mid value vlen vf)by(apply(Y3g s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(header_drops mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(width_pos vlen vf);lia) (YI _ _ _ _ Scan M)Header)as Drop.
unfold room in*;rewrite G in Drop;exact Drop.
Qed.
Lemma leaf_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbIZ s fr node ->evaluate(Yzx,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbHD in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(leaf_drops entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma extension_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKc s fr node ->evaluate(Yzx,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbIA _ _ _ _ _ _ _ _ _ _ YbHD L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKb(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKa;cbn;auto. }
change(room z+2<=room entry);exact(extension_drops entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma branch_call_drops {F} (s t:state 64 F)sp fr rest node:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YbKj s fr node ->evaluate(Yzx,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_&Low&Top&Links)Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash)Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&ret&z&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as<-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YbIA _ _ _ _ _ _ _ _ _ _ YbHD L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKB(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(branch_drops entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbKD _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbKC _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem finish_call_drops {F} root(start u t:state 64 F)sp fr rest:YdP2 root start ->mapped u ->reached root start YZE u ->YkH u sp(fr::rest) ->evaluate(Yzx,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]); [exact(leaf_call_drops u t sp fr rest node Map P Nd Leaf Call)|exact(extension_call_drops u t sp fr rest node Map P Nd Ext Call)|exact(branch_call_drops u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QdYl.
Module QdYm.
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
Import QT QU QN Qbe QaZ Qar QQ QgX.
Import alist.
Import QaC QJ QU QaZ QgM Qaf QQ Qao Qay QoR Qu6 QbT QbM Qbq Qms Qfl QdKF QdKK Qo6 QeC.
Import panSem.
Import QN QU Qbq QQ QT QaC Qms Qqu QJ Qao Qa7f Qaf QaM.
Import Qo6 Qa8Q Qar.
Import panProps.
Import QgX Qap Qbe QaZ Qms Qdd Qa7 QgM.
Import Parameters.
Import Qu8.
Import ProtectedGlobal Qo6 Qa4.
Import Qar Qwh QdYP QdKK Qa8Q Qa8M QuD Qa8P Qa7t Qqu Qu6 Qaf8 QaJT Qlw QdYk QdYl.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition nd_e:exp 64:=match YhW with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match YhW with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:YhW=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq YrN YZE)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table YrN with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YL8 with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table YrN=Some scan_price/\cell_body walk_table YL8=Some push_price/\ arena_check grows YrN=true/\arena_check grows YL8=true/\arena_check grows YcAs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YA YZE+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows YhW=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price YhW YrN nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Ybq(set_var k v s)q n) ->Ybq s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Ypt k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->Ybq s p b ->Ybq s(If e p q)(YA(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite YaO in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite<-?YaO in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(Yaz YA p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold Yix in K;cbn[option_map]in K;assert(Eq:k=YA(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIf root start.
Hypothesis Sites:YdP2 root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start YhW s ->mapped s ->YZ s ->YkH s sp(q::rest) ->evaluate(YhW,s)=(None,t) ->source_work YA YhW s=Some k ->exists next after,YkH t next after/\((exists new,after=new::q::rest) /\k<=push_row/\room t<=room s \/after=rest/\k<=walk_row/\room t+2<=room s).
Proof.
intros Here M(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown YhW s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
rewrite walk_shape in Run,Here.
destruct(Yd3 _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(YgT _ _ _ Read)as(node& ->).
destruct(Yd3 _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(YgT _ _ _ Tag)as(kd& ->).
destruct(Yd3 _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(Yd3 _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya5 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbB q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YkH entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start YZE mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbId entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1&Q2&G1&G2&G3).
assert(Me:mapped entry)by exact M;pose proof(YI _ _ _ _ Scan Me)as Mm.
pose proof(grown YrN entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcX s _ _))with(room last)in Mono|-*.
destruct(YbIe entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0&after0&Final0&_).
pose proof Choice as Choice0;unfold YZE in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid Yb77)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-   pose proof(YbIX mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final&Pop).
exists sp,rest;split;[repeat(apply YbIg;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya5 _ _ _ _ Choice)as(fin&Call&Tail).
pose proof(finish_call_drops root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcAs fin last None G3(YI _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-   assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,YkH last next(new::q::rest)).
{ destruct(YbGB entry mid YrN _ _ eq_refl(proj2 K)Scan)as(nod&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbU _ _(YbM _ 4)YrN(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_&Fit&Low1&Order&High&_).
destruct Mid as(Su&_&TopM&LinksM).
destruct(YbGO mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)as(new&_&_&_&New&_).
exists new,new;exact New. }
destruct Moved as(new&next&Final).
exists next,(new::q::rest);split;[repeat(apply YbIg;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:Ybq s YhW push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as<-.
apply dec_at;intros v V3;injection V3 as<-.
apply Yxw;[exact(fun r1 t1 k1 E1 N1 W1=>Ykaf F _ _ _(Ykal F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(YrN,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as<-.
unfold YZE;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>Ykaf F _ _ _(Ykal F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End QdYm.
Module QdYn.
Import Qo6.
Import Qgr QmN.
Import Qaf8 SiteTracker QT Qab QQ.
Import QpE Qbp QaX Qa3 QaP Qcs QN Qap QaH QJ.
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
Import QeG Qa2 QaH.
Import QT QN QQ Qar Qa3 QaN5 QJ Qgr QmN.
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
Import QT QN Qbe Qar QQ Qad.
Import alist.
Import QJ QgM Qjb QQ Qao QbA Qay QoR QbM Qms Qfl QdKF QdKK Qo6 QeC.
Import panSem.
Import Qad QN Qet QQ QT Qms QJ Qjb Qao Qa7f QaM.
Import Qo6 Qa8Q Qar Qp0.
Import panProps.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdYP QdKK Qa8Q Qp0 Qaf8 QdYm Qf0 QuO QdYk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rate:N:=10000000000000.
Local Opaque walk_table YhW.
Fixpoint straight(p:prog 64) :bool:=match p with Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Seq x y|If _ x y=>straight x&&straight y|panLang.Call(Some(_,None))_ _|panLang.Skip=>true|While _ b=>straight b|_=>ordinary_code p end.
Lemma straight_sound {F} p:straight p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBY r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(YaBZ _ H _ _ _ E)|discriminate H].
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
Lemma walk_plain:straight YhW=true/\straight(While Yig YhW)=true.
Proof. Local Transparent YhW. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YhW.
  Lemma arena_gap {F} (s u:state 64 F):YZ s ->YZ u ->room u+2<=room s ->room u+8<=room s.
Proof.
intros(p&f&g&(P&_)&_&L&_&_&_&A&_) (q&h&i&(Q&_)&_&U&_&_&_&B&_).
apply aligned_iff in A;apply aligned_iff in B.
change(w2n p mod 8=0)in A;change(w2n q mod 8=0)in B.
change(w2n p<=w2n Yy)in L;change(w2n q<=w2n Yy)in U.
unfold room,lift,YoG;rewrite P,Q;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)L),(proj2(N.leb_le _ _)U).
rewrite(proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n p))), (proj2(N.ltb_ge _ _) (N.le_sub_l(w2n Yy) (w2n q))).
pose proof(N.div_mod(w2n p)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n q)8 ltac:(discriminate));lia.
Qed.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YA(While Yig YhW)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yig.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIf root start.
Hypothesis Sites:YdP2 root start.
Hypothesis Size:YbGL root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:YkH s sp frames ->eval s Yig=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent Yig.
intros(_&_&Top&Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_&NZ&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[Yig Yvt eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:YkH s sp[] ->eval s Yig=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_&_&Top&_)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[Yig Yvt eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;reflexivity.
Qed.
Local Opaque Yig.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s sp frames ->evaluate(While Yig YhW,s)=(None,t) ->source_work YA(While Yig YhW)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yig)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhW,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Yaz YA YhW(dec_clock s))as[j J].
rewrite<-?YaO,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YhW P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykh]in W;destruct(Yaz YA(While Yig YhW)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbHK(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHK(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Yix Yn4 YyZ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s q[q] ->pays rate s(While Yig YhW)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdYn.
Module QdYo.
Import Qo6.
Import Qgr QmN.
Import Qaf8 SiteTracker QT Qab QQ.
Import QpE Qbp QaX Qa3 QaP Qcs QN Qap QaH QJ.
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
Import QeG Qa2 QaH.
Import QT QN QQ Qar Qa3 QaN5 QJ Qgr QmN.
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
Import QT QN Qbe Qar QQ.
Import alist.
Import QJ QgM Qjb QQ Qao QbA Qay QoR QbM Qms Qfl QdKF QdKK Qo6 QeC.
Import panSem.
Import QN QQ QT Qms QJ Qjb Qao Qa7f QaM.
Import Qo6 Qa8Q Qar Qp0.
Import panProps.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdYP QdKK Qa8Q Qp0 Qaf8 QdYm Qf0 QuO QdYk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdYn QdYg.
Definition rate:N:=7000000000000.
Lemma rate_checked:walk_row+push_row+8<=8*rate/\fill_loop_price<=rate*depth/\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth Yig.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIf root start.
Hypothesis Sites:YdP2 root start.
Hypothesis Size:YbGL root start.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s sp frames ->evaluate(While Yig YhW,s)=(None,t) ->source_work YA(While Yig YhW)s=Some k ->k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&_).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yig)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhW,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Yaz YA YhW(dec_clock s))as[j J].
rewrite<-?YaO,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound YhW P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykh]in W;destruct(Yaz YA(While Yig YhW)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YI _ _ _ _ B M) (YbHK(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHK(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
pose proof(QdYg.walk_row_work F(dec_clock s)None u j M B ltac:(discriminate)J)as Bill.
assert(Kq:k=4+(j+h))by(cbn[option_map Yix Yn4 YyZ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s q[q] ->pays rate s(While Yig YhW)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_&Lp&_).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End QdYo.
Module QdYp.
Import Qo6 Qaf7.
Import QahP Qafl Qafp.
Import QafR Qgr QmN QafS Qafk.
Import Qaf8 SiteTracker QT Qab QQ Qaw Qah.
Import Qcl QxJ Qcn QpE Qbp QaX Qf9 Qa3 QaP Qcs QG QN Qap QaH QJ.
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
Import QahP QDK.
Import Qar0 QafS QeG Qfy Qa2 QaH.
Import QT QN QQ Qah Qaw Qar Qa3 QaN5 QJ QG Qgr QmN.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QCY.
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
Import QT QN Qbe Qar QQ.
Import alist.
Import QJ QgM Qjb QQ Qay QoR QbM Qa6P Qms QG Qcl Qcn Qfl QdKF QdKK Qo6 QeC Qaw Qah.
Import panSem.
Import QN QQ QT Qms QJ Qjb Qa7f QG QaM.
Import Qaf5 Qo6 Qa8Q QsV Qar.
Import panProps.
Import Qap Qbe Qms Qjl Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdKK Qa8Q Qaf7 Qaf5 Qaf8 QsV Qa6P Qf0.
Import Qj2 QkT QdYo QdYk.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdP2 QG.entry_call start/\YbIf QG.entry_call start/\YbGL QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdxP input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQQ(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdRA input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQN start M B Sites)as Fill;pose proof(YdP3 QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdP1 start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YC5 with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YC5=Seq(While Yig YhW)tail_after.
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
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YC5,tail_price)].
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
refine(Ya8 _ _ _(Yab _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YC5 tail_price).
{ intros s R M;destruct(YdOk start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb26 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdYp.
Module QdYq.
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
Import QN QQ Qay QT QJ Qj2 QdYQ QdYP.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYh QdYi QdKK QdYj.
Section Price.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma YlCO f ps p sh n s:FLOOKUP Yi f=Some(ps,(p,sh)) ->reference f=Some n ->reached root start p s ->mapped s ->pays hash_rate s p n.
Proof.
intros D B R M;unfold reference in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite YlAr in D;injection D as _<- _.
exact(YlCH root start s R M).
Qed.
Lemma priced p n:quote p=Some n ->paid hash_rate root start p n.
Proof.
intros Q;refine(quote_marks hash_rate root start _ _ no_marks reference YlCO _ _ _ Q).
- intros f ps b sh k D P;apply Ydr;exact(YlAq F _ _ _ _ _ D P).
- intros q m I;rewrite QdYp.no_regions in I;contradiction.
Qed.
Theorem finish_paid:paid hash_rate root start finish_code YlCM.
Proof.
destruct prices_ok as(R&T&Read&Price&Parts&Step).
refine(quote_marks hash_rate root start _ _ ranges reference YlCO _ _ _ Price).
- intros f ps b sh k D P;apply Ydr;exact(YlAq F _ _ _ _ _ D P).
- intros q m I;rewrite Parts in I;destruct I as[Eq|[Eq|[]]];injection Eq as<- <-.
+intros s _ M;refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)_ M _);[vm_compute;reflexivity|].
intros r t k;exact(Ykaf F _ _ _(YlAq F)Read s r t k M).
+exact(YlCN root start(priced _ _ R)(priced _ _ T)).
Qed.
End Price.
End QdYq.
Module QdYr.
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
Import QN Qay QT QJ QkT QdYQ QdYP Qbx.
Import List Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdYh QdKK QdYj.
Import QdYq Qms Qa7t Qqu Qwh QdYS.
Definition YlCP(p:prog 64):option N:=match p with|If(Cmp Equal _ _)_ _=>Some scan_price|DecCall _ _ _ _ _=>Some push_price|_=>None end.
Definition YlCQ f:=if bool_decide(f=strlit "_node_rlp_finish")then Some YlCM else None.
Definition row_fee:=Eval vm_compute in match heap_quote hash_rate(YaI YMX)YlCP YlCQ YhW with Some n=>n|None=>0 end.
Print row_fee.
Lemma YlCR:heap_quote hash_rate(YaI YMX)YlCP YlCQ YhW=Some row_fee/\ marked_regions YlCP YhW=[(YrN,scan_price);(YL8,push_price)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem row_paid {F} root(start:state 64 F):paid hash_rate root start YhW row_fee.
Proof.
destruct YlCR as(Price&Marks).
refine(quote_marks hash_rate root start _ _ YlCP YlCQ _ _ _ _ Price).
- intros f ps b sh k D P;apply Ydr;exact(YlAq F _ _ _ _ _ D P).
- intros f ps p sh n s D B R M;unfold YlCQ in B;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;injection B as<-;rewrite finish_decl in D;injection D as _<- _.
exact(finish_paid root start s R M).
- intros q m I;rewrite Marks in I;destruct arms_checked as(Scan&Push&G1&G2&G3).
destruct I as[Eq|[Eq|[]]];injection Eq as<- <-;intros s _ M.
+refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)G1 M _).
intros r t k;exact(Ykaf F _ _ _(Ykal F)Scan s r t k M).
+refine(pays_flat hash_rate grows s _ _(fun j=>growing_env j)G2 M _).
intros r t k;exact(Ykaf F _ _ _(Ykal F)Push s r t k M).
Qed.
End QdYr.
Module QdYs.
Import Qo6.
Import Qgr QmN.
Import Qaf8 SiteTracker QT Qab QQ.
Import QpE Qbp QaX Qa3 QaP Qcs QN Qap QaH QJ.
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
Import QeG Qa2 QaH.
Import QT QN QQ Qar Qa3 QaN5 QJ Qgr QmN.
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
Import QT QN Qbe Qar QQ.
Import alist.
Import QJ QgM Qjb QQ Qao QbA Qay QoR QbM Qms Qfl QdKF QdKK Qo6 QeC.
Import panSem.
Import QN QQ QT Qms QJ Qjb Qao Qa7f QaM.
Import Qo6 Qa8Q Qar Qp0.
Import panProps.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar QdKK Qa8Q Qp0 Qaf8 QdYS Qf0 QuO QdYQ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Import QdYT QdYh QdYr.
Definition rate:N:=450000000000.
Lemma rate_checked:row_fee+push_row+8+8*hash_rate<=8*rate/\ row_fee+A*YbGG scratchEnd+hash_rate*depth<=rate*depth/\hash_rate<=rate.
Proof. vm_compute;repeat split;discriminate. Qed.
Local Opaque row_fee push_row hash_rate rate depth Yig YbGG scratchEnd.
  Lemma frame_count {F} (s:state 64 F)sp frames:YkH s sp frames ->N.of_nat(List.length frames)<=YbGG scratchEnd.
Proof.
Local Transparent YbGG.
intros(_&Low&_&Chain);pose proof(YbGF _ _ _ Chain).
unfold YbGG;apply N.div_le_lower_bound;[discriminate|lia].
Qed.
Local Opaque YbGG.
Lemma reserve {F} (s:state 64 F)sp frames:YkH s sp frames ->row_fee+A*N.of_nat(List.length frames)+hash_rate*room s<=rate*room s.
Proof.
intros P;destruct rate_checked as(_&R&H).
pose proof(frame_count s sp frames P)as Le.
assert(B:depth<=room s)by(unfold room;lia).
pose proof(N.mul_le_mono_l _ _ A Le);nia.
Qed.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:YbIf root start.
Hypothesis Sites:YdP2 root start.
Lemma walk_total:forall c(s t:state 64 F)sp frames k r,clock s=c ->reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s sp frames ->evaluate(While Yig YhW,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While Yig YhW)s=Some k ->k+left rate r t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt&_&High).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k r Ck Here M Ar Packed E Nt W.
pose proof(reserve s sp frames Packed)as Hold.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s Yig)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection E as<- <-;injection W as<-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as<-;injection E as<- <-;cbn[left List.length N.of_nat];lia. }
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(YhW,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Yaz YA YhW(dec_clock s))as[j J].
rewrite<-?YaO,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
pose proof(row_paid root start(dec_clock s)Inside M res u j B)as Paid.
change(room(dec_clock s))with(room s)in Paid.
destruct res as[res|].
{ pose proof(straight_sound YhW(proj1 walk_plain)_ _ _ B)as Bad.
destruct res;try contradiction;injection E as<- <-;specialize(Paid Nt J);cbn[Ykh Yix Yn4 YyZ option_map]in W;assert(Kq:k=4+(j+0))by congruence;cbn[left]in*;lia. }
specialize(Paid ltac:(discriminate)J);cbn[left]in Paid.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next&after&New&Move).
cbn[Ykh]in W;destruct(Yaz YA(While Yig YhW)u)as[h H];rewrite H in W.
assert(Next:reached root start(While Yig YhW)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite<-Ck;lia. }
pose proof(IH _ Lt u t next after h r eq_refl Next(YI _ _ _ _ B M) (YbHK(dec_clock s)u None M Ar B Logic.I)New E Nt H)as Rest.
assert(Stride:room u+2<=room s ->room u+8<=room s).
{ apply arena_gap;[exact Ar|exact(YbHK(dec_clock s)u None M Ar B Logic.I)]. }
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Yix Yn4 YyZ]in W;congruence);rewrite Kq.
unfold A in*;destruct Move as[((new& ->) &J1&R1)|(-> &J1&R1)];cbn[List.length]in*;rewrite ?Nat2N.inj_succ in*;[nia|specialize(Stride R1);nia].
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While Yig YhW)s ->mapped s ->YZ s ->YkH s q[q] ->pays rate s(While Yig YhW)4.
Proof.
intros Here M Ar Packed r t k E Nt W.
pose proof(walk_total _ s t q[q]k r eq_refl Here M Ar Packed E Nt W);lia.
Qed.
End Loop.
End QdYs.
Module QdYt.
Import Qo6 Qaf7.
Import QahP Qafl Qafp.
Import QafR Qgr QmN QafS Qafk.
Import Qaf8 SiteTracker QT Qab QQ Qaw Qah.
Import Qcl QxJ Qcn QpE Qbp QaX Qf9 Qa3 QaP Qcs QG QN Qap QaH QJ.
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
Import QahP QDK.
Import Qar0 QafS QeG Qfy Qa2 QaH.
Import QT QN QQ Qah Qaw Qar Qa3 QaN5 QJ QG Qgr QmN.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QCY.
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
Import QT QN Qbe Qar QQ.
Import alist.
Import QJ QgM Qjb QQ Qay QoR QbM Qa6P Qms QG Qcl Qcn Qfl QdKF QdKK Qo6 QeC Qaw Qah.
Import panSem.
Import QN QQ QT Qms QJ Qjb Qa7f QG QaM.
Import Qaf5 Qo6 Qa8Q QsV Qar.
Import panProps.
Import Qap Qbe Qms Qjl Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdKK Qa8Q Qaf7 Qaf5 Qaf8 QsV Qa6P Qf0.
Import Qj2 QkT QdYs QdYQ.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdP2 QG.entry_call start/\YbIf QG.entry_call start/\YbGL QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdxP input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQQ(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdRA input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQN start M B Sites)as Fill;pose proof(YdP3 QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdP1 start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition rate:N:=690000000000.
Lemma use_larger {F} (s:state 64 F)p:pays QdYs.rate s p 4 ->pays rate s p 4.
Proof.
intros P r t k E Nt W;pose proof(P r t k E Nt W)as X.
assert(T:4<QdYs.rate/\ QdYs.rate<=rate)by(vm_compute;split;[reflexivity|discriminate]).
destruct r as[r|];[destruct r|];cbn[left]in X|-*;try nia;assert(B:room t<=room s)by nia;nia.
Qed.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YC5 with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YC5=Seq(While Yig YhW)tail_after.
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
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YC5,tail_price)].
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
refine(Ya8 _ _ _(Yab _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YC5 tail_price).
{ intros s R M;destruct(YdOk start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[apply use_larger;exact(walk_pays QG.entry_call start Protect Sites s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb26 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
Print root_paid.
End QdYt.
Module QdYu.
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
Import QU QT QbT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qgc Qu6 QbT Qj2 Qet QJ QeQ Qg2 QaP QkT Qm0 QdYQ Qa6P.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
  Lemma work_more {F}(s:state 64 F)p a b:Ybq s p a ->a<=b ->Ybq s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YTW(count_word "sw") (YTW zero(1+((scan_cost(below(strlit "i") (var "cap"))storage_row r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(Yb6x(globals s))as H;destruct(_<? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(Yh guestFn_mpt_root)z ->forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as<-.
pose proof Yb28 as D0;revert D0 P;generalize(Yh guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _<- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLR) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)storage_row) (fun r1=>bind(region_quote no_marks no_loops callee YEU) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSI) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Wit:YbZ root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row storage_row YEU account_row YkLR YkLU YSI scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YkLQ(YkLY r L).
Proof.
intros Row s R M.
destruct phrases as(_&_&_&_&_&_&_&_&_&_&E1&E2&E3).
rewrite E1 in R|-*;unfold YkLY;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab&pos&Tab&Slot&Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YLq _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+intros st y;exact(Y4K "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+intros st H;exact H.
+exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+exact M.
+apply YRj;[discriminate|apply YDK].
+exact(YDK _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YI _ _ _ _ Run M)(YkLX u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YkLR t ->paid C root start YY9(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_&_&_&_&_&_&_&_&E1&E2&_).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as<-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YkLQ(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+vm_compute;reflexivity.
+intros st v _ _;reflexivity.
+intros st _;reflexivity.
+exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+exact M.
+apply YDK.
+vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YI _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start storage_row r1 ->YbZ root start YEU r3 ->YbZ root start account_row r4 ->YbZ root start YSI e ->YbZ root start YG5(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybq s YG5(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSF root start);[exact R|];intros v V R1.
pose proof(YLq _ _ _ _ _ Tab Slot V)as ->.
apply(YSF root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YRj;[discriminate|apply YDK]).
rewrite E2 in R2|-*.
apply Yxw.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")storage_row pos r1 L _ small _ _ _ Row1 _ M(YDK _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y4K "cap" storage_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkLH(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkLI;[| |exact M3].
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
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YRj;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc3B;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YEU YkLN pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y4K "cap" YEU pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YDK|apply YRj;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSF root start);[exact R6|];intros av AV R7.
pose proof(YLq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc3B;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSI apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y4K "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YDK|apply YRj;[discriminate|apply YDK]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
Local Opaque region_quote heap_quote YG5 YY9 mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:marked_regions(mark_at "pass" a)storage_row=[(YY9,a)] /\ marked_regions(mark_at "cap" b)replay=[(YG5,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->YbZ root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Pass:paid C root start YY9(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start storage_row r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YP2 root start _ _ replay n Env _ Q);apply YS4;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdYu.
Module QdYv.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QzH Qcg QyO QAf QdKl Qzw Qyl QdXb.
Import Qds Qg3 Qrl QnR Qay.
Import finite_map.
Lemma YlCS {F} f cost P(s:state 64 F)vs body ls sh k r t: @spec_ok F f(Qg3.priced cost P) ->mapped s ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=cost vs/\ match r with Some(panSem.Return v)=>P vs v|_=>True end.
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
End QdYv.
Module QdYw.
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
Import QN QQ Qao QJ QbT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qds Qrl QnR Qay.
Import finite_map.
Import QdYv QU QT QN.
Import List.
Import extra.
Import ListNotations.
Lemma YlCT {F} (s:state 64 F)args body ls rt v z j:mapped s ->QJ.entry_call s(strlit "u256_to_be_min")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YA body(set_locals ls(dec_clock s))=Some j ->YFX 0 32 v.
Proof.
intros M(vs&_&L&_)E W;rewrite(proj1 M)in L.
exact(proj2(YlCS _ _ _ _ _ _ _ _ _ _ _(YhxR F)M L E ltac:(discriminate)W)).
Qed.
Lemma YlCU {F} (s:state 64 F)x y name body ls rt n:mapped s ->Ya s name n ->w2n n<=32 ->QJ.entry_call s(strlit "rlp_encode_bytes") [x;y;Var Local name]body ls rt ->QbT.Ybq(set_locals ls(dec_clock s))body 1440.
Proof.
intros M N B(vs&A&L&_)r t k E Nt W;rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A.
assert(Shape:exists a b,vs=[a;b;ValWord n]).
{ revert A;generalize(eval s x),(eval s y);intros[a|][b|]Q;try discriminate Q;injection Q as<-;eauto. }
destruct Shape as(a&b& ->).
pose proof(proj1(YlCS _ _ _ _ _ _ _ _ _ _ _(Yhx8 F)M L E Nt W))as H.
change(k<=Ys2(w2n n))in H;unfold Ys2 in H;lia.
Qed.
End QdYw.
Module QdYx.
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
Import QT QbT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm QbT Qj2 QJ QeQ Qao Qg2 QaP QkT Qm0 QdYv QnR QdYQ QdYu Qcg QyO QAf QdYw Qrl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Opaque root_lookup.
  Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d: (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) ->takes s f args d -> (forall body ls rt v z j,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YA body(set_locals ls(dec_clock s))=Some j ->PostV v) -> (forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->mapped s ->pays C s(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h H];rewrite H in W;destruct(evaluate(q,entry))as[o2 y]eqn:Q;pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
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
Definition enc_slot:=YkLK 1 hot_slot.
Definition make_slot:=YkLK 1 enc_slot.
Definition copy_slot:=YkLK 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[]end.
Definition enc_target:=match enc_slot with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition enc_source:=match enc_slot with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma slot_shapes:hot_slot=DecCall(strlit "n")One(strlit "u256_to_be_min")min_args enc_slot/\ enc_slot=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot/\ make_slot=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions(mslot n)slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=YA make_slot+(84+(b-C*40)).
Definition enc_fee C b:=YA enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=YA hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:Yhi root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot(slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1&E2&E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C(YFX 0 32) (strlit "n")One(strlit "u256_to_be_min")min_args enc_slot s 10000(enc_fee C b)0 _(grows_takes s(strlit "u256_to_be_min")min_args M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(YlCT s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]make_slot u 1440(make_fee C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+intros body ls rt En;exact(YlCU u enc_target enc_source(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YDK) (proj2 Post)En).
+intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]copy_slot m 84 b 40 _(args_take m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
*intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
*intros last t val ->Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End QdYx.
Module QdYy.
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
Import QT Qao QQ QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QxY QzP QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Lemma mpt_code:code_of "mpt_from_witness" mpt_in.
Proof. unfold code_of;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)storage_row)).
Definition funding_tail:=YkLK 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)storage_row=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YY9,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YA funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Wit:YbZ root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(Yte _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Definition low_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLR) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)storage_row) (fun r1=>bind(region_quote no_marks no_loops callee YEU) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSI) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:YbZ root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->YbZ root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YY9(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start storage_row r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YP2 root start _ _ replay n Env _ Q);apply YS4;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdYy.
Module QdYz.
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
Import QT QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qet QJ QeQ QaN Qg2 QaP Qad Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Qcg QdYQ.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:YdR C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le&Heap).
assert(Up:Qcz.room s+depth<=room s)by(unfold Qcz.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=Qcz.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low&H);destruct(YkUp low t H)as(hp& (hq&Hq&Lo&Hi) &R).
pose proof(Ytr t hq Hq Hi)as Eq;unfold Qcz.room,room,lift in*;destruct(N.ltb_spec(w2n Yy)(YoG(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in*;rewrite(Low eq_refl);nia.
Qed.
End QdYz.
Module QdZ0.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QJ Qsx QoT Qhj Qem Qzm Qm0.
Local Opaque root_lookup.
Import QJ QeQ Qao Qg2 QaP Qm0.
Local Opaque root_lookup.
Definition YlCV(r:option(panSem.result 64))extra:=match r with Some(panSem.Return _)=>0%N|_=>extra end.
Section Step.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable extra:N.
Definition YlCW(price:mlstring->option N):=forall f ps p sh a,FLOOKUP Yi f=Some(ps,(p,sh)) ->price f=Some a ->forall s r t k,reached root start p s ->mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=a+YlCV r extra.
Lemma YlCX price:Yhi root start price ->YlCW price.
Proof.
intros P f ps p sh a D A s r t k R M E Nt W.
exact(N.le_trans _ _ _(P _ _ _ _ _ D A _ _ _ _ R M E Nt W)(N.le_add_r _ _)).
Qed.
Definition fast_price(name:mlstring)(n:N)(price:mlstring->option N)(f:mlstring):=if bool_decide(f=name)then Some n else price f.
Lemma YlCY price:YlCW price ->forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Proof.
intros Env p s f args body ls rt a R M Cu Step(vs&_&L&_).
rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh a D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
End Step.
End QdZ0.
Module QdZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa18 Qa0Y QgX Q7F QaC Qa17 Qa7 Qa1C QdXt QdXs.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
Definition tally bytes fs mode:=48*bytes+439*chain_work fs+pending mode+221.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbD next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+875<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 1096;change(pending 1)with 875;destruct f;cbn[chain_work Ya9u];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s YbB root ->Ya s YeL(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd YhK,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbD hp' fp sp' /\ Ya t YbB root' /\ Ya t YeL(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaH8 t mode hp') /\ tally(residual hp')fs' mode+875<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHY s Mode)in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbB root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbD next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHZ entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcX s(set_var YeL(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 875;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHa entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAE entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHF entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdZ1.
Module QdZ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa0z QbC Qa1H Qa1D QgX Q7F Qa18 Qf0 Qa1I QdZ1 QdXs.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=48*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yro s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Yro s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+221<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFq s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHo s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[chain_work Ya9u];change(pending 0)with 0;try change(pending 2)with 1096;lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHk in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+due mode<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold Yph in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(due 2)with 221;change(pending 2)with 1096;try change(pending 1)with 875;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->).
exists(48*residual hp);split;[unfold tally;change(due 0)with 221;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaFy s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHe s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[unfold tally,residual;cbn[chain_work Ya9u];change(due 0)with 221;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split].
Qed.
End QdZ2.
Module QdZ3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QxB Qa0N Qa0K QU QA8 Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qqb QU QT QN.
Import QaO QaC QA8 QQ Qa0O Qa0N QxB Qa0F Qdb Qaj Qbn Qao Qay QbM Qa8 Qa0K.
Import QtK Qa0H Qa0P Qa0Q Qa0R QeL Qlw QbT.
Import list.
Import Qds Qg3 QrN Q8A.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition walk_rank base limit pos(ends:list(word 64)):=47+624*YiW(w2n base) (YkF base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Yq2 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YoB pos ->YkF base pos<x ->x<=limit ->1+YiW(w2n base)x limit<=YiW(w2n base) (YkF base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNs base(pos-base)%w B)as S0;fold(YkF base pos)in S0.
pose proof(YkNr(w2n base) (YkF base pos) (YkF base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n base)x limit(YkF base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya75,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya77 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Yq2;subst t.
assert(Hfloor:Ya78 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->evaluate(Y9G,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3u _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Yq2;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Yq2 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YQG h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YAo(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8a,s)=(None,t) ->exists pos' finish' top' floor' ends',Yq2 t base limit pos' finish' top' floor' ends' /\ YkF base pos<YkF base pos' /\ YkF base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5e _ _ _ _ _ _ _ stack)as U.
destruct(Ya5g _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5d _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8a)in E;cbn[Ya8a evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y4T,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMR _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YAo in fit;split;[lia|split;lia]].
unfold Yq2,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y4T,s)=(None,t))in E.
destruct(Ya8Z s t base limit pos finish top floor ends _ _ M ltac:(unfold Yq2;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YAo in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YoB p.
Proof.
intros M L ->E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
destruct(Yaz YA(Yh guestFn_rlp_item_header) (set_locals(FEMPTY|++ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YoB p)M(YB4 F _)eq_refl eq_refl(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w&_&B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends:mapped s ->Yq2 s base limit pos finish top floor ends ->evaluate(Ya8p,s)=(None,t) ->exists n,n+577<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8s in E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8P _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
assert(Read:YoB pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(Ya8o _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YQG h len flag) (set_locals(locals s)z))in*.
destruct(Yd3 _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8q local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(Yd3 _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8r local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Yq2 s3 base limit pos finish top floor ends).
{ unfold Yq2,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya78 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7E;[repeat split;discriminate|]);exact post.
Qed.
Import QaP.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdY2.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Yq2 s base limit pos pos top floor ends ->evaluate(snd YnS,s)=(r,t) ->r<>Some TimeOut ->source_work YA(snd YnS)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8v,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8v,YaO in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Y9G,s)=(r,t))in Run.
change(Yix 4(work_layer YA(source_work YA)Y9G s)=Some k)in W.
rewrite<-YaO in W.
destruct(Yaz YA Y9G s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Yda((fun _=>None))Y9G=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YdY(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb1 F YA(snd YnS)573 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YnS) (snd YnS),s)=(r,t) ->r<>Some TimeOut ->source_work YA(While(fst YnS) (snd YnS))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YA(fst YnS) (snd YnS) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YA(While(fst YnS) (snd YnS)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya8y in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YoB pos))as[In|Bad].
+assert(L:YkF base pos<YkF base finish).
{ assert(N:YkF base pos<>YkF base finish).
{ unfold YkF;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5e _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8u(snd YnS)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Yq2(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8v,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+624*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb1 F YA(snd YnS)573 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybq s(Yh guestFn__rlp_validate_items_body) (walk_cost 573(YiW(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9P in E,W.
unfold walk_cost;set(size:=YiW(w2n p0)0(w2n len0)).
replace(17+(47+624*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+624*size))))))by(change(2+(2+(4+(2+(7+(47+624*size)))))=17+(47+624*size));lia).
eapply Ypt;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Ypt _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YB5 _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YkF base(base+len)%w).
assert(off:YkF base base=0)by(unfold YkF;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Yq2,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaO in Work;cbn[work_layer]in Work.
set(loop:=While(fst YnS) (snd YnS))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+624*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,YkF;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaO in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(47+624*size)) ||change(1+(q+2)<=7+(47+624*size));nia.
Qed.
End QdZ3.
Module QdZ4.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
Import Qk7 QxB Qo4 QnS Qbx Qa8 Qlw QrN QdIx Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz QdZ3.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybq:=(@QbT.Ybq F).
Definition validate_steps size:N:=144+624*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybq s(Yh guestFn_rlp_validate_items) (validate_steps(YiW(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YiW(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybq _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybq s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YA(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YA c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YdY(YaI Y39)Y8B(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGO p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YdY(YaI Y39)Y8B(YaKf(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YdY(YaI Y39)Y8B _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YA in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhsp.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=624.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YiW(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YoB p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*YiW(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YAo _ ?h ?b,In:YoB _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlAi p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YAo _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YoB _,Fit:YAo _ ?h ?b|- _=>pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(YUZ(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YiW(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=YiW(w2n p)0(w2n len) ->k<=count_steps(YiW(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=YiW(w2n p)0(w2n o) /\a<=20+count_rate*YiW(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YoB(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YiW(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ YiW(w2n p)0(w2n o)+1<=YiW(w2n p)0(w2n o+w2n t) /\ YiW(w2n p)0(w2n o)+YiW(w2n(p+o)%w)0(w2n t)<=YiW(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Yi8 len);pose proof(Yi8 p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNs p o B);pose proof(Y6E p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNr(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhwD c(n2w 1))as S1;rewrite Y1J in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye2(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YUZ(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YoB _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YUZ(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Y6E p o(w2n(len-o)%w))as R;pose proof(Yi8 p);pose proof(Yi8 len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNr(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdZ4.
Module QdZ5.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx Qa8 QrN Q8A QdXz QdZ4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb1 F YA(Yh guestFn_rlp_list_count) (count_steps YgD).
Proof.
refine(Ypa F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YgD in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydq F(YaI decode_table).
Proof.
apply set_price;[exact(YSt 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Yda(YaI decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb1 F YA(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Yda _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YgD,item_cost,decode_cost).
End QdZ5.
Module QdZ6.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz QdZ4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=440.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps YgD+540*YgD.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps YgD+540*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdZ6.
Module QdZ7.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbx Qa5X Qsy Qa3I Qa5Y Qa5W Qa8 Qar QT QN QQ Qao Qf0 Q7F Qbn QJ Q7t.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpk QdXz QdZ4 Q8A QrN.
Definition quick_read:=Q7t.capped_prices|+ (strlit "rlp_item",QdZ6.item_cost) |+ (strlit "rlp_list_count",count_steps YgD) |+ (strlit "rlp_list_to_slices",QdZ6.slices_cost) |+ (strlit "rlp_decode_fully",QdZ5.decode_cost).
Definition capped_prices:=List.fold_left YkO1 YkO2 quick_read.
Lemma capped_prices_sound F:@Ydq F(YaI capped_prices).
Proof.
unfold capped_prices;apply YkO4;unfold quick_read.
refine(YlX _ _ _ _ _ _ _ _(QdZ5.decode_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdZ6.slices_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdZ5.count_price F)).
refine(YlX _ _ _ _ _ _(Q7t.capped_prices_sound F)_(QdZ6.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Yda(YaI capped_prices) (snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Yda(YaI capped_prices) (snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat5(YaI capped_prices) (Y31(YYJ decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat5(YaI capped_prices) (Y31(YYJ decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaI YYJ Y31 decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YafX F(strlit "_decode_witness_node") (Y31(YYJ decoder_row))).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F(YYJ decoder_row) (fun s hp fp sp=>Yasx decoder_row s hp fp sp Row)). }
exact(Yaff _ _ _(capped_prices_sound F) (Yafn _ _ _(capped_prices_sound F)Node)YafW _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZ7.
Module QdZ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qf0 Qbn Qao Qay Qa8 Qbx Qcg.
Import Q7t QdZ7 QbM.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeL with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeL)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd YhK with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=21287455584669.
Lemma other_quote:Yda(YaI capped_prices)other=Some other_price.
Proof. vm_cast_no_check(eq_refl(Some other_price)). Qed.
Print other_price.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdZ8.
Module QdZ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa1C QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 QdKg QdKf QdKh Qcg Qcz QdZ8.
Import QdXs QdZ1 QdZ2 Q7t QdZ7 QdYA QbM.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeL w ->w<>n2w 1 ->mapped s ->evaluate(snd YhK,s)=(res,t) ->res<>Some TimeOut ->source_work YA(snd YhK)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd YhK,s)=evaluate(other,s))by(apply Ynk;exact G).
rewrite A in E.
destruct(Yaz YA other s)as[k K].
assert(B:@Yb1 F YA other other_price)by exact(YdY _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YA(If(Cmp Equal(Var Local YeL)(panLang.Const(n2w 1)))YRu other)s=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaO in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdXs QdZ1 QdZ2.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=87400000000000/\ 4800000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+48)/48.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YA witness_scan s=Some k ->k+owed C r t<=YA witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykd8 C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=100000000000*due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Ytr z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+221)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHq _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Spend:bank d+(j+YA witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+48))48 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(due mode)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdZ9.
Module QdZA.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 QrN Q8A QdXz QdZ4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdZ6 Qad QcJj.
Lemma slice_cap(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=YgD ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YhwE _ D)as[L U];unfold YgD in N.
unfold YNL,Yct in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Yhxk);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Yhxl F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Definition slices_cost:N:=1000+count_steps YgD+540*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps YgD+540*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Yhxk in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End QdZA.
Module QdZB.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbx Qa5X Qsy Qa3I Qa5Y Qa5W Qa8 Qar QT QN QQ Qao Qf0 Q7F Qbn QJ Q7t.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpk QdXz QdZ4 Q8A QrN.
Definition quick_read:=Q7t.capped_prices|+ (strlit "rlp_item",QdZ6.item_cost) |+ (strlit "rlp_list_count",count_steps YgD) |+ (strlit "rlp_list_to_slices",QdZA.slices_cost) |+ (strlit "rlp_decode_fully",QdZ5.decode_cost).
Definition capped_prices:=List.fold_left YkO1 YkO2 quick_read.
Lemma capped_prices_sound F:@Ydq F(YaI capped_prices).
Proof.
unfold capped_prices;apply YkO4;unfold quick_read.
refine(YlX _ _ _ _ _ _ _ _(QdZ5.decode_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdZA.slices_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdZ5.count_price F)).
refine(YlX _ _ _ _ _ _(Q7t.capped_prices_sound F)_(QdZ6.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Yda(YaI capped_prices) (snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Yda(YaI capped_prices) (snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat5(YaI capped_prices) (Y31(YYJ decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat5(YaI capped_prices) (Y31(YYJ decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaI YYJ Y31 decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YafX F(strlit "_decode_witness_node") (Y31(YYJ decoder_row))).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F(YYJ decoder_row) (fun s hp fp sp=>Yasx decoder_row s hp fp sp Row)). }
exact(Yaff _ _ _(capped_prices_sound F) (Yafn _ _ _(capped_prices_sound F)Node)YafW _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZB.
Module QdZC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay Qa8 QdKg QdKf Qcg Qcz.
Import panProps.
Import QdXs QdZ1 QdZ2 QdZ9 QbM.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->YdR C(set_var key v s)q n) ->YdR C s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YA(Dec key sh e q)+j+owed C o z<=YA(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:YdR C s p a ->YdR C s(Seq p(panLang.Return e)) (1+(a+YA(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YA(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YA(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YA(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QsE Q7t QdZB.
Definition witness_rate:N:=4800000000000.
Definition body_allowance C:=YA witness_scan+23*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=87400000000000/\ 4800000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,YdR C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->YdR C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- YdR _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[chain_work]in L;change(pending 1)with 875 in L;nia.
- exact(fun R=>proj2(YdS witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End QdZC.
Module QdZD.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcc Qar Qcg QdZC Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdZD.
Module QdZE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbx Qcg.
Import panProps.
Import QbM Qff Q7t QdZC.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaI capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdZD Qcl Qcn QJ QG.
Definition YlCZ:N:=Eval vm_compute in body_allowance witness_rate+100.
Definition from_base:N:=Eval vm_compute in(YlCZ+6170446031349).
Definition decode_base:N:=(YlCZ+6170446031243).
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",(YlCZ+54));(strlit "_decode_witness_node_mpt",(YlCZ+21)); (core_name,(YlCZ+0))].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>YcM witness_rate QG.entry_call(set_clock k s0) (Ybh funded_prices)).
Proof.
refine(Ya8 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Y53 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Ydr;exact(capped_prices_sound _ f ps p sh m L Q).
- apply Ywp.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdZE.
Module QdZF.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qcc Qar Qcg QdZC Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdZE QyO QJ.
Definition mpt_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition mpt_in:=Yh guestFn_mpt_from_witness.
Theorem funded_mpt C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)mpt_in s ->mapped s ->YdR C s mpt_in from_base).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn funded_environment))).
intros input ctxt s0 k(D&Facts&Prices).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u Site Mu;set(start:=set_clock k s0)in*.
assert(A:YZ u).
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
pose proof(proj1(YdS mpt_in u t r ltac:(vm_compute;reflexivity)Mu H E R));nia.
Qed.
End QdZF.
Module QdZG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbn Qao Qa8 Qbx Qcg Qcz.
Import panProps.
Import QbM Q7t QdKm QdZ7.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some YkdM.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaI capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=YkdB) ->@Yb1 F YA p 150.
Proof.
intros D.
assert(Q:exists n,Yda(YaI capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(YdY _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb1 F YA leaf_body leaf_cost.
Proof.
refine(YCj _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply YkdN with(p:=nonce_step);[exact YkdK|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply YkdN with(p:=YkdB);[exact YkdL|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QdZG.
Module QdZH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Qaa Q53.
Import Ast.
Import Parameters.
Import QbC Qf0 Qa1I Qbn Qao Qay Qa8 Qbx Qcg.
Import panProps.
Import QbM Q7t QdKm QdZ7.
Import Qdo Qc0 Qbn QdZG.
  Section Upto.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition upto s p n:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=n.
Lemma YlCa s p n:@Yb1 F YA p n ->mapped s ->upto s p n.
Proof. intros B M r t k E Nt W;exact(B s r t k M E Nt W). Qed.
Lemma YlCb s key sh e q n:(forall v,eval s e=Some v ->upto(set_var key v s)q n) ->upto s(Dec key sh e q)(YA(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;lia].
destruct(bool_decide _);[|injection W as<-;lia].
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q v eq_refl o z j B Nt J)as P.
change(YA(Dec key sh e q)+j<=YA(Dec key sh e q)+n);lia.
Qed.
Lemma YlCc s p q a b:upto s p a ->(forall u,evaluate(p,s)=(None,u) ->upto u q b) ->upto s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ L Nt J)as X;injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ L ltac:(discriminate)J)as X;pose proof(Q u eq_refl _ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
  Definition YlCd f:exp 64:=RField 2(Var Local(strlit f)).
Definition length_ok f cap s:=forall n,eval s(YlCd f)=Some(ValWord n) ->w2n n<=cap.
Definition YlCe f cap args:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w cap))(YlCd f))(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip.
Definition length_loop f p:prog 64:=While(Cmp asm.Lower(Var Local(strlit "i"))(YlCd f))p.
Lemma YlCf f cap s t:FLOOKUP(locals t)(strlit f)=FLOOKUP(locals s)(strlit f) ->length_ok f cap s ->length_ok f cap t.
Proof. intros Same Ok n E;apply Ok;unfold YlCd in*;cbn[eval]in*;rewrite Same in E;exact E. Qed.
Lemma YkX7 f cap args s t:cap<dimword 64 ->mapped s ->evaluate(YlCe f cap args,s)=(None,t) ->t=s/\length_ok f cap s.
Proof.
intros Small M E;pose proof(QZH.YIy _ _ s t(proj1 M)E)as ->;split;[reflexivity|].
destruct(eval s(Cmp asm.Lower(panLang.Const(n2w cap))(YlCd f)))as[[[w]| |]|]eqn:G;try solve[unfold YlCe in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;discriminate E].
destruct(classical_dec(w=n2w 0))as[->|Ne];[|destruct(Qamf.YdmP _ args s s w(proj1 M)G Ne E)].
destruct(QJf.YeTq s _ _ G)as(x&y&X&Y&Le).
cbn[eval]in X;injection X as<-;intros n N;rewrite N in Y;injection Y as<-.
rewrite w2n_n2w,N.mod_small in Le by exact Small;exact Le.
Qed.
Lemma YlCg f p cap s:nested_stride(strlit "i")p=Some 1 ->keeps_local(strlit f)p=true ->body_without_continue p=true -> @Yb1 F YA p 150 ->cap<dimword 64 ->mapped s ->Ya s(strlit "i")(n2w 0) ->length_ok f cap s ->upto s(length_loop f p)(YA(length_loop f p)+(YA(length_loop f p)+150)*cap).
Proof.
intros St Keep No Cost Small M I Ok r t k E Nt W.
refine(Yos YA _ p(fun u n=>mapped u/\length_ok f cap u/\exists i,Ya u(strlit "i")i/\w2n i<=cap/\n=cap-w2n i)150 _ _ _ _ _(conj M(conj Ok(ex_intro _(n2w 0)(conj I(conj(N.le_0_l _)(eq_sym(N.sub_0_r cap)))))))E Nt _ W).
intros z n v res u(Mz&Okz&i&Iz&Le& ->)G Nz _ B Good.
destruct(Qy9.lower_true z _ _ v G Nz)as(x&y&X&Y&Lt).
pose proof(eq_trans(eq_sym X)Iz)as Xi;injection Xi as ->.
pose proof(Okz y Y)as Cap.
split;[intros j J;exact(Cost(dec_clock z)res u j Mz B Good J)|].
destruct res as[a|];[destruct a;try lia;exfalso;exact(YaHp _ No _ _ B)|].
pose proof(YhI(strlit "i")p 1 St(dec_clock z)i Iz)as Next;rewrite B in Next.
pose proof(YeO(strlit f)(p,dec_clock z)Keep None u B(or_introl eq_refl))as Same.
assert(Up:w2n(i+n2w 1)%w=w2n i+1)by(rewrite Yq by lia;reflexivity).
exists(cap-w2n(i+n2w 1)%w);split;[lia|split;[exact(YI _ _ _ _ B Mz)|split;[exact(YlCf f cap(dec_clock z)u Same Okz)|]]].
exists(i+n2w 1)%w;split;[exact Next|split;[lia|reflexivity]].
Qed.
End Upto.
  Definition starts f(p:prog 64):bool:=match p with Seq(If(Cmp asm.Lower _(RField _(Var Local v)))_ _)_=>bool_decide(v=strlit f)|_=>false end.
Definition YlCh a b(p:prog 64):option N:=if starts "f0" p then a else if starts "f1" p then b else None.
Definition part f:prog 64:=match QkT.marked_regions(fun p=>if starts f p then Some 0 else None)leaf_body with(p,_)::_=>p|_=>panLang.Skip end.
Definition YlCi(p:prog 64):prog 64:=match p with Seq _ q|Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition nonce_rest:=Eval vm_compute in YlCi(YlCi(YlCi(YlCi(part "f0")))).
Definition balance_rest:=Eval vm_compute in YlCi(YlCi(YlCi(YlCi(part "f1")))).
Definition YlCj:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[Var Local(strlit "acct_out");panLang.Const(n2w 8)];panLang.Const(n2w 32)].
Definition restart:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Example YbF2:part "f0"=Seq(YlCe "f0" 8[panLang.Const(n2w 21)])(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))).
Proof. vm_compute;reflexivity. Qed.
Example balance_shape:part "f1"=Seq(YlCe "f1" 32[panLang.Const(n2w 22)])(Seq YlCj(Seq restart(Seq(length_loop "f1" YkdB)balance_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition quote:=Yda(YaI capped_prices).
Definition worth o:N:=match o with Some n=>n|None=>0 end.
Definition plain p:N:=worth(quote p).
Definition YlCk f p cap:=YA(length_loop f p)+(YA(length_loop f p)+150)*cap.
Definition YlCl:N:=Eval vm_compute in 1+(plain(YlCe "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlCj+(1+(plain restart+(1+(YlCk "f1" YkdB 32+plain balance_rest))))))).
Definition no_loops(_:exp 64)(_:prog 64):option N:=None.
Definition nonce_tail:N:=Eval vm_compute in worth(QkT.region_quote(YlCh None(Some YlCl))no_loops(YaI capped_prices)nonce_rest).
Definition YlCm:N:=Eval vm_compute in 1+(plain(YlCe "f0" 8[panLang.Const(n2w 21)])+(YA(Dec(strlit "nonce")One(panLang.Const(n2w 0))panLang.Skip)+(YA(Dec(strlit "i")One(panLang.Const(n2w 0))panLang.Skip)+(1+(YlCk "f0" nonce_step 8+nonce_tail))))).
Definition YlCn:N:=Eval vm_compute in worth(QkT.region_quote(YlCh(Some YlCm)None)no_loops(YaI capped_prices)leaf_body).
Print YlCn.
Lemma quoted {F}p n:quote p=Some n ->@Yb1 F YA p n.
Proof. exact(YdY _(capped_prices_sound F)p n). Qed.
Lemma YlCo:YlCl=1+(plain(YlCe "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlCj+(1+(plain restart+(1+(YlCk "f1" YkdB 32+plain balance_rest))))))).
Proof. vm_cast_no_check(eq_refl YlCl). Qed.
Lemma YlCp:YlCm=1+(plain(YlCe "f0" 8[panLang.Const(n2w 21)])+(YA(Dec(strlit "nonce")One(panLang.Const(n2w 0))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest)))+(YA(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(length_loop "f0" nonce_step)nonce_rest))+(1+(YlCk "f0" nonce_step 8+nonce_tail))))).
Proof. vm_cast_no_check(eq_refl YlCm). Qed.
Lemma plain_ok p:quote p<>None ->quote p=Some(plain p).
Proof. unfold plain;destruct(quote p);[reflexivity|contradiction]. Qed.
Local Opaque quote plain.
Theorem YlCq {F}:@Yb1 F YA(part "f1")YlCl.
Proof.
intros s r t k M;revert r t k;rewrite balance_shape.
rewrite YlCo;fold(upto s(Seq(YlCe "f1" 32[panLang.Const(n2w 22)])(Seq YlCj(Seq restart(Seq(length_loop "f1" YkdB)balance_rest))))(1+(plain(YlCe "f1" 32[panLang.Const(n2w 22)])+(1+(plain YlCj+(1+(plain restart+(1+(YlCk "f1" YkdB 32+plain balance_rest))))))))).
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact M]|intros u E;destruct(YkX7 "f1" 32 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact M]|intros u Z].
pose proof(YI _ _ _ _ Z M)as Mu.
pose proof(YlCf "f1" 32 s u(YeO(strlit "f1")(YlCj,s)eq_refl None u Z(or_introl eq_refl))Ok)as Oku.
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact Mu]|intros v A].
destruct(Yc5 _ _ _ _ A)as(x&X& ->);cbn[eval]in X;injection X as<-.
apply YlCc.
- refine(YlCg "f1" YkdB 32(set_var(strlit "i")(ValWord(n2w 0))u)eq_refl eq_refl eq_refl(scan_row _(or_intror eq_refl))ltac:(reflexivity)Mu _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlCf "f1" 32 u _ _ Oku);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact(YI _ _ _ _ L Mu)].
Qed.
Definition always {F}(_:prog 64)(_:state 64 F):Prop:=True.
Lemma YlCr {F}a b p n:(forall q m,List.In(q,m)(QkT.marked_regions(YlCh a b)p) ->@Yb1 F YA q m) -> @QJ.context_checks F always(fun _=>true)no_loops p ->QkT.region_quote(YlCh a b)no_loops(YaI capped_prices)p=Some n ->@Yb1 F YA p n.
Proof.
intros Parts Checks Q s r t k M E Nt W.
refine(QkT.Y2d(YlCh a b)no_loops(YaI capped_prices)always(fun _=>true)(fun _ _ _ _ _ _ _ _=>Logic.I)_ p n _ Checks Q s r t k Logic.I M E Nt W).
- intros f ps q sh m D L z ? ? ? _ Mz;exact(capped_prices_sound F f ps q sh m D L z _ _ _ Mz).
- apply QkT.YS4;intros q m In z ? ? ? _ Mz;exact(Parts q m In z _ _ _ Mz).
Qed.
Lemma YlCs {F}:@Yb1 F YA nonce_rest nonce_tail.
Proof.
refine(YlCr None(Some YlCl)nonce_rest nonce_tail _ _ _).
- assert(R:QkT.marked_regions(YlCh None(Some YlCl))nonce_rest=[(part "f1",YlCl)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact YlCq.
- unfold nonce_rest;cbn;repeat split;intros extra Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Theorem nonce_part {F}:@Yb1 F YA(part "f0")YlCm.
Proof.
intros s r t k M;revert r t k;rewrite YbF2.
rewrite YlCp;refine(_:upto s _ _).
apply YlCc;[apply YlCa;[apply quoted,plain_ok;vm_compute;discriminate|exact M]|intros u E;destruct(YkX7 "f0" 8 _ s u ltac:(reflexivity)M E)as(-> &Ok)].
apply YlCb;intros v V;cbn[eval]in V;injection V as<-.
apply YlCb;intros v V;cbn[eval]in V;injection V as<-.
apply YlCc.
- refine(YlCg "f0" nonce_step 8(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "nonce")(ValWord(n2w 0))s))eq_refl eq_refl eq_refl(scan_row _(or_introl eq_refl))ltac:(reflexivity)M _ _).
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+refine(YlCf "f0" 8 s _ _ Ok);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros w L;apply YlCa;[exact YlCs|exact(YI _ _ _ _ L M)].
Qed.
Theorem YlCt {F}:@Yb1 F YA leaf_body YlCn.
Proof.
refine(YlCr(Some YlCm)None leaf_body YlCn _ _ _).
- assert(R:QkT.marked_regions(YlCh(Some YlCm)None)leaf_body=[(part "f0",YlCm)])by(vm_compute;reflexivity).
intros q m In;rewrite R in In;destruct In as[In|[]];injection In as<- <-;exact nonce_part.
- unfold leaf_body;cbn;repeat split;try(intros extra Bad;discriminate Bad).
- vm_compute;reflexivity.
Qed.
End QdZH.
Module QdZI.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl QcR Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QJ QdZG QdZH.
  Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ QdZG Qzt QcR Qe4 Qwh.
Definition account_args:=match FLOOKUP Yi(strlit "decode_account_from_leaf")with Some(ps,_)=>ps|None=>[]end.
Lemma account_decl:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some(account_args,(leaf_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlCu:=(strlit "ws_account_leaf",QdYY.leaf_steps)::root_layers.
Lemma YlCv:YYE YlCu.
Proof.
assert(D:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_leaf,Comb[One;One;One])))by(vm_compute;reflexivity).
refine(YL3 _ _ _ _ _ _ root_layers_covered D _).
refine(Ya8 _ _ _ Ycn);intros input ctxt s0 k _;apply Ydr;apply QdYY.YRQ.
Qed.
Definition account_seed:=(strlit "decode_account_from_leaf",YlCn)::YlCu.
Definition price_of m p:=match Ym4(over m)2(Yh p)with Some k=>k|None=>0 end.
Definition optional_cost:=Eval vm_compute in price_of account_seed guestFn_ws_get_account_optional.
Definition root_cost:=Eval vm_compute in price_of((strlit "ws_get_account_optional",optional_cost)::account_seed)guestFn_ws_storage_root_of.
Definition account_layers:=[(strlit "ws_storage_root_of",root_cost);(strlit "ws_get_account_optional",optional_cost)].
Definition refreshed:=account_layers++account_seed.
Lemma account_prices_ok:YYE refreshed.
Proof.
apply Ykam;[|vm_compute;reflexivity].
refine(YL3 _ _ _ _ _ _ YlCv account_decl _).
refine(Ya8 _ _ _ Ycn);intros input ctxt s0 k _;apply Ydr;exact YlCt.
Qed.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:YYE cached.
Proof.
refine(Ykam refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Print cache_cost.
Print optional_cost.
Print root_cost.
End QdZI.
Module QdZJ.
Import Qo6 Qaf7.
Import QahP Qafl Qafp.
Import QafR Qgr QmN QafS Qafk.
Import Qaf8 SiteTracker QT Qab QQ Qaw Qah.
Import Qcl QxJ Qcn QpE Qbp QaX Qf9 Qa3 QaP Qcs QG QN Qap QaH QJ.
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
Import QahP QDK.
Import Qar0 QafS QeG Qfy Qa2 QaH.
Import QT QN QQ Qah Qaw Qar Qa3 QaN5 QJ QG Qgr QmN.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QCY.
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
Import QT QN Qbe Qar QQ.
Import alist.
Import QJ QgM Qjb QQ Qay QoR QbM Qa6P Qms QG Qcl Qcn Qfl QdKF QdKK Qo6 QeC Qaw Qah.
Import panSem.
Import QN QQ QT Qms QJ Qjb Qa7f QG QaM.
Import Qaf5 Qo6 Qa8Q QsV Qar.
Import panProps.
Import Qap Qbe Qms Qjl Qa7 QgM.
Import Parameters.
Import ProtectedGlobal Qo6.
Import Qar Qwh QdKK Qa8Q Qaf7 Qaf5 Qaf8 QsV Qa6P Qf0.
Import Qj2 QkT QdYn QdYk.
Open Scope N_scope.
Local Opaque evaluate.
  Definition walk_facts {F}(start:state 64 F):Prop:=mapped start/\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) /\ YdP2 QG.entry_call start/\YbIf QG.entry_call start/\YbGL QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 YkLD)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:YdYT start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ydz2 input ctxt s0 k D Roots Next)as Records.
destruct(YhsN input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdxP input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdQQ(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7y start).
{ apply(YdWa input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdRA input ctxt s0 k D Sites(initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(YdQN start M B Sites)as Fill;pose proof(YdP3 QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdP1 start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YC5 with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YC5=Seq(While Yig YhW)tail_after.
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
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YC5,tail_price)].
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
refine(Ya8 _ _ _(Yab _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env&Map&Arena&Sites&Protect&Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in*.
destruct quotes_checked as(Q0&Q1&Q2&Q3&Q4&Tp&_);destruct bodies_named as(D1&D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YC5 tail_price).
{ intros s R M;destruct(YdOk start s Map Arena R)as(Ar&q&Packed);rewrite tail_shape in R|- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YI _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as<- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ Yb26 P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdZJ.
Module QdZK.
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
Import QN QT QQ QaQ Qad QJ QG QaT Qlc QbY Qcc Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qj2 QdYQ Qad Qet.
Definition cap_mark(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Theorem cap_arenas {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YG5 u ->YZ u.
Proof.
intros M B U P Time Site.
refine(Yld cap_mark start u YG5 lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma cap_space {F}(s:state 64 F):YZ s ->QdYQ.room s<=251658241+depth.
Proof.
intros(hp&fp&sp& (Ph&_) &Low&High&_).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold QdYQ.room,lift,YoG;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End QdZK.
Module QdZL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN.
Open Scope N_scope.
Import QbT.
Import Ast.
Import Qsy.
Local Opaque Yi.
Import QJ QdYQ.
Lemma YlCw C available {F} p q(s:state 64 F)a b:room s<=available ->pays C s p a -> (forall u,evaluate(p,s)=(None,u) ->Ybq u q(b+C*room u)) ->Ybq s(Seq p q) (1+((a+C*available)+b)).
Proof.
intros Init left right r t k E good W;pose proof(N.mul_le_mono_l _ _ C Init)as Room;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+((a+C*available)+b));lia.
- destruct(Yaz YA q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J)as Cost;cbn[QdYQ.left]in Cost;pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+((a+C*available)+b));lia.
Qed.
End QdZL.
Module QdZM.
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
Import QU QT QbT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qgc Qu6 QbT Qj2 QJ QeQ Qg2 QaP Qm0 QdYQ QdZL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdYu.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=YTW(count_word "sw") (YTW zero(1+((scan_cost(below(strlit "i") (var "cap"))storage_row r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Wit:paid C root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=available.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start storage_row r1 ->YbZ root start YEU r3 ->YbZ root start account_row r4 ->YbZ root start YSI e ->YbZ root start YG5(heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybq s YG5(heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSF root start);[exact R|];intros v V R1.
pose proof(YLq _ _ _ _ _ Tab Slot V)as ->.
apply(YSF root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YRj;[discriminate|apply YDK]).
rewrite E2 in R2|-*.
apply(YlCw C available);[exact Initial| |].
{ refine(counted_pays C root start s2(strlit "i")(var "cap")storage_row pos r1 L _ small _ _ _ Row1 _ M(YDK _ _ _)Cap Fit).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y4K "cap" storage_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
}
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkLH(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
match goal with|- Ybq _ _(?d+(w+?h)+C*room s3) =>replace(d+(w+h)+C*room s3)with(d+((w+C*room s3)+h))by lia end.
apply YkLI;[| |exact M3].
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
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YRj;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc3B;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YEU YkLN pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y4K "cap" YEU pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YDK|apply YRj;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSF root start);[exact R6|];intros av AV R7.
pose proof(YLq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc3B;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSI apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y4K "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YDK|apply YRj;[discriminate|apply YDK]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End QdZM.
Module QdZN.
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
Import QT Qao QQ QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QdZF QdZE QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM.
Definition fee b:=YA funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(Yte _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v ->Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.
Definition low_root_calc available L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLR) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)storage_row) (fun r1=>bind(region_quote no_marks no_loops callee YEU) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSI) (fun e=>region_quote(mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee from_base=Some n ->YbZ root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YY9(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start storage_row r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C from_base available small Counts Fund Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YP2 root start _ _ replay n Env _ Q);apply YS4;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost available r1 r3 r4 from_base e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdZN.
Module QdZO.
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
Import Qb8 QT Qai QJ QY QN QG.
Import words.
Import QG QaiF Qa6 Qag QQ QJ QN QT QU Qby QaH Qai QY QgW QaX Qae Qad Qac Qah QaT QaL Qaw QZ QhI QaI QbY Qb8 Qab Qat QfS QaE Qeg Qa9 QbX QtT QfF Qgk Qap.
Import QbP Qee.
Import option.
Import QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QaYS QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb Qox QiP.
Import QaI QNI QKL Qas QZ QQf QaE Qat Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qaw Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QaI QNI Qb1F QZ QaL QQ QaH Qgk Qac QJ Qab QfF QY QN Qae Qby.
Import Base.
Import Qaw Qas QZ QaM Qgk QfF Qat Qad QU Qby QiB QcYc QcYd QT Qah QbP QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ QaJ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr Qgy Qot QdG Qb6.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import Qcy QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy QbP Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qah Qaw Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qb8 QaH QT QU Qap QN QQ QaL QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7 Qvr.
Import Qad Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qb6 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 Qtl QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import QaJ Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qai Qow QOD Qcy Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qr7 Qhl Qeg Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT QdG Qk2 Qdx QpI QSu QyS QaE Qas QaL Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG Qby Qae Qad QbP Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QAl QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QhI QbY Qb8 Qeg Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QNF Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb Qox QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke QwX.
Import Qkm.
Import Qwr QD2 QME QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat Qa6 QEH QaL.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel QIS.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qtl QRk QhD QaJ.
Import Qef.
Import Qcy Qb6 Qaw.
Import Q7l Qae QbRy Qac Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj QbP Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbP QbF QmV QjF Qna Qng Qpd Qgs QaI QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq Qkh QZ Qab Qac QfW Qfp Ql5 Qae QfY Qa2 QoP Qbp QaP Qjv Qa6 Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr Qsm QdG Qb6 Qgy Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QaJ QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qeg Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb Qox QiP.
Import Qah Qaw.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO Qac QaI QdO Qab QaQ QT Qag QU QQ QJ QN QED Qat QaL QiN QaE QZ Qas QG QY Qae Qai QaT QH7 Qa6 Qad QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QaE QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaI QbY QZ Qae Qad Qh5.
Import QY9 QcqI Qa6 QaX.
Import QaZc QaYF.
Import QQb.
Import QgW.
Import QZ Qa9.
Import QcK QaQ QU Qah QED QY Qdc Qlc Qot QdO Qqh QJ QaI Qab QQ QG QN QT Qac Qad QaT QaJ QcvS QcvU Qctd QC6 Q5P Q1J Qat Qae QdE8 Qc3r Q4Z Qr5 QaE QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 Qb8 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF Qai Qaw QdG QaM QrM Qao1 QaoC Qao4 Qao2 Qao3 Qao7 Qgy Qao6 QaL QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdEy QdFw.
Import QdG0 QdIb Qj2 QdIc QKR QdBz Qaqw Qot Qat QaJ QH7 Qang Qap2 Qaqq Qao6 Qaog.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition table_limit:=4194301.
Example table_limit_checked:YDs 20=table_limit.
Proof. vm_compute;reflexivity. Qed.
Lemma capacity_mono stride:20<=stride ->YDs stride<=table_limit.
Proof.
intros W;rewrite<-table_limit_checked;unfold YDs.
apply N.sub_le_mono_r,N.div_le_compat_l;lia.
Qed.
  Import QwX Qeg.
Definition YlCx:N:=2097150.
Lemma instance_limit {F}(s:state 64 F)hp r:mapped s ->Ybl s hp r ->exists pos,Yan s(Yo r)24 pos/\w2n pos<=YlCx.
Proof.
intros M R.
destruct R as(_&Key&_&_&_&_&_&_&pos&next&live&slots&Lay&_&_&Bal&Bound&_).
pose proof(YauF _ _ _ _ _ _ _ _ _ M Lay)as(Cap&_).
pose proof(proj1(proj2(proj2(proj2(proj2 Lay)))))as Wide.
assert(W:20<=table_stride r).
{ unfold YlI in Key;lia. }
pose proof(capacity_mono(table_stride r)W)as Width.
exists pos;split;[apply Lay|].
unfold YuK in Bal;unfold YlCx,table_limit in*.
destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z|];lia.
Qed.
Lemma instance_room {F}(s:state 64 F)hp r:Ybl s hp r ->w2n(Yo r)+88<=w2n hp.
Proof. intros(_&_&_&_&_&_&_&Top&pos&nx&live&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);unfold Yde in*;lia. Qed.
Section Replay.
Context {F:Type}.
  Theorem replay_is_quiet(start en:state 64 F)cache upper bs storage ws lo hi:mapped start ->base_addr start=n2w 2701131776 ->(forall key,List.In key YBY ->YiN start key) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Yhl start ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ya en(strlit "out")upper ->YQR en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y65 start en upper ws lo hi bs storage ->YkLu en upper hi.
Proof.
intros M B Constants P Pw Sites En H Al Cap External Placed Gap(_&Low&Sp&Hi&Older&Ws&Layout&Bs&BsFit& (top&row&Hp&Slot&Row&Size) &Sw&Ready&Width&Floor).
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
intros q caller D E Path.
destruct(YdxC start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P Pw En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path)as(r&_&_&Q).
exact Q.
Qed.
End Replay.
Example YPM:keeps_key(strlit "bs")YdE list_site=true/\keeps_key(strlit "ws")YdE YaM=true/\ keeps_key(strlit "bs")YdE YaM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem root_counts_at_entry input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjyO start(1+1) ->Yhl start -> (forall b,reached QG.entry_call start YaM b ->YlE YaM b(YjA start)Y8g) ->forall en,reached QG.entry_call start replay en ->1<=clock en ->YUS replay en YlCx.
Proof.
intros D start Arch Pairs Frames en Re Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Pairs))as(U&P).
pose proof(path_mapped _ _ _ _ M Re)as Men.
  destruct(Yds6 start en(proj1 M)Re)as(e&site&caller&args&ls&rt&Block&At&Here&Enter&Een).
destruct(Yds2 e caller site args(path_mapped _ _ _ _ M Block)At Here)as(b&sys&before0&Beacon&Rs&Prefix0&End0).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
assert(L:lreach YaM b site caller)by exact(ProofBatch0064.Qan0.lreach_compose _ _ _ _ _ _(YAH _ _ _ _ _ Prefix0)End0).
destruct before_root_checked as(Mark1&Mark2&Checked&Phrase).
destruct(YsW list_mark(strlit "compute_state_root")YaM list_site b caller site args Mark1 L Here)as(y&PathY&Ly).
pose proof(YAH _ _ _ _ _ PathY)as Lb.
pose proof(reached_trans _ _ _ _ _ _ Rb(Y8 _ _ _ _ Lb))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
assert(Alive:1<=clock caller).
{ destruct Enter as(vs&_&_&A);lia. }
assert(Tc:1+1<=clock caller)by(rewrite Een in Cut;change(1<=clock caller-1)in Cut;lia).
assert(Ty:1+1<=clock y)by(pose proof(Yas _ _ _ _(Y8 _ _ _ _ Ly));lia).
  destruct(YdxL input ctxt s0 k en D Re U P Frames)as(ws&lo&hi&bs&storage&upper&cache&H&Al&Lim&Out&Placed&Gap&Layout).
pose proof Layout as(F1&F2&F3&F4&F5&Ws&F7&Bs&F9& (hc&row&Hc&Slot72&Row&Size) &Sw&Ready&Width&Floor).
assert(hc=cache)by(unfold Yn in Hc,H;rewrite Hc in H;injection H as X;exact X);subst hc.
destruct location_keys_checked as(_&_&CBs&_).
assert(BsY:FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-Bs,Een;change(FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals caller)(strlit "bs"));symmetry.
exact(proj2(Yaf _ _ CBs _ _ _ _(proj1 My)(proj1 YPM)(Y8 _ _ _ _ Ly))). }
  assert(WsBs:w2n ws+8<=w2n bs).
{ destruct(Yk4H input ctxt s0 k b sys 0 D U P Rb Rs ltac:(lia))as(w0&b0&lo0&hi0&Ws0&Bs0&Room&_).
assert(E1:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ rewrite Een;exact(proj2(Yaf _ _ QdFw.witness_name_kept_here _ _ _ _(proj1 Mb)(proj1(proj2 YPM))(Y8 _ _ _ _ L))). }
assert(E2:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals b)(strlit "bs")).
{ rewrite Een;exact(proj2(Yaf _ _ CBs _ _ _ _(proj1 Mb)(proj2(proj2 YPM))(Y8 _ _ _ _ L))). }
rewrite Ws,Ws0 in E1;injection E1 as ->;rewrite Bs,Bs0 in E2;injection E2 as ->;lia. }
  destruct(YsW Yds0(strlit "compute_state_root")list_site Yds1 y caller site args Mark2 Ly Here)as(before&Path&End).
pose proof(reached_trans _ _ _ _ _ _ Ry(Y8 _ _ _ _(YAH _ _ _ _ _ Path)))as Rbefore.
pose proof(path_mapped _ _ _ _ M Rbefore)as Mbefore.
assert(Entered:exists ll lt,QJ.entry_call y(strlit "build_block_access_list_rlp")[]listbody ll lt).
{ destruct YkB4 as(kk&sh&q&Es&_).
destruct(QdDo.lreach_first _ _ _ _ Ly)as[(E&_)|(r&u&Step&_)].
- rewrite E,Es in Here;destruct Here as(Bad&_);discriminate Bad.
- rewrite Es in Step;inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 _ _ _];subst.
exists ll,lt.
pose proof(QdF0.YXr y _[]bd ll lt listbody My Enter1 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
exact Enter1. }
destruct Entered as(ll&lt&Eq0).
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry YkB5 Eq0)as Rl.
destruct(Arch y[]ll lt bs Rl Eq0 Ty BsY)as(bo&arr&pl&rows&n&cell&Cat&Room&Reads).
pose proof Cat as(_& (idx&hj&key&log&owner&tab&Hj&_&Jy&_&_&_&LogBo&BoArr&_) &_).
set(low:=n2w(w2n log+YP):word 64).
assert(Lw:w2n low=w2n log+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(YjyM y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as Band.
destruct(YkLp y bs bo arr pl rows n cell log low Reads Cat Room Jy Lw)as(hp&st&ac&Hy&Ty0&Rst&Rac).
set(J:=spared y bs low arr)in*.
set(P0:=fun s:S=>YkLm s hp bs st ac J).
assert(Frame:forall s t:S,Yj t=Yj s ->P0 s ->P0 t)by(intros s t E;exact(YkLo s t hp bs st ac J E)).
assert(Calls:YlE list_site y P0 YkB3).
{ intros q u f xs body ls1 rt1 Lq Hq Allowed Eq z r Body Own.
unfold YkB3 in Allowed;apply Bool.orb_true_iff in Allowed as[G|G];apply bool_decide_spec in G;subst f.
- destruct(YkB6 y q u xs Lq Hq)as(-> & -> & ->).
assert(Own1:P0 y)by exact(Frame(Yj y)y eq_refl Own).
apply(Frame z(Yj z)eq_refl).
pose proof(QdF0.YXr y _[]body ls1 rt1 listbody My Eq ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Hq Eq)as Rl1.
exact(YkLs start y z ls1 r bo arr pl rows n bs cell low hp st ac M Base Rl1 Body Cat Band Hy Rst Rac Own1).
- exact(Ydrw list_site y P0 _ q u _ xs body ls1 rt1(proj1 My) (YdsI list_site y P0 8(proj1 My))Lq Hq validation_preserves_block_state Eq z r Body Own). }
assert(Before:P0 before).
{ apply(Frame(Yj before)before eq_refl).
refine(Y70 list_site y P0(fun _=>false)Yds0 YkB3 _ _ _ _(proj1 My)_ Calls Path Checked(lr0 _ _)_).
- intros p No;discriminate No.
- exact(Frame y(Yj y)eq_refl Ty0). }
rewrite Phrase in End.
destruct(Yds5 before caller site args replay ls rt Mbefore End Here Enter)as(upper0&Hp&_&Out0&Heap&Mem&Dom&Byte&Glob&Grow&Cap).
rewrite<-Een in Out0,Heap,Mem,Dom,Byte,Glob.
unfold Ya in Out0,Out;rewrite Out in Out0;injection Out0 as<-.
pose proof Before as((h1&Hh1&Lh1&Lim1) &_).
assert(h1=upper)by(unfold Yn in Hp;rewrite Hh1 in Hp;injection Hp as X;exact X);subst h1.
assert(NotHeap:strlit "bs"<>strlit "heap_ptr")by discriminate.
assert(Ten:YkLm en hp bs st ac J).
{ refine(YkLn before en hp bs st ac J J Dom Byte _(Glob(strlit "bs")NotHeap)_ _ _ _ Before).
- exists(Yac upper(n2w 32));split;[exact Heap|specialize(Grow Lim1);lia].
- intros;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros ? ? ? _ _;now rewrite Mem.
- intros x Jx;split;[intros ? ? ? _ _;now rewrite Mem|exact Jx]. }
destruct Ten as(_&_&Bs88&Ss&Sa&Os&Oa&Rds&Rda&Values).
assert(Same:Yo st=Yo storage).
{ destruct Ss as(_&A),Sw as(_&B0);unfold Yl in A,B0;rewrite A in B0;injection B0 as X;exact X. }
rewrite Same in Values.
assert(Counted:forall r,w2n bs+80<=w2n(Yo r) ->Ybl en hp r ->YkLt en upper hi YlCx(Yo r)).
{ intros r Above Rr;split;[lia|split;[pose proof(instance_room en hp r Rr);lia|exact(instance_limit en hp r Men Rr)]]. }
refine(YkM6 en cache upper hi row storage bs(Yo ac)YlCx Men H Al Lim(proj1 Row)Bs Slot72 F9 ltac:(lia)Sw Ready Sa(replay_is_quiet start en cache upper bs storage ws lo hi M Base(YXh input ctxt s0 k D)U P Pairs Re H Al Lim Out Placed Gap Layout)Floor _ _ _).
- rewrite<-Same;exact(Counted st Os Rds).
- exact(Counted ac Oa Rda).
- refine(YkLj en _ _ _ _ Values);intros v(x& <- &Above&Rx&_);exact(Counted x Above Rx).
Qed.
End QdZO.
